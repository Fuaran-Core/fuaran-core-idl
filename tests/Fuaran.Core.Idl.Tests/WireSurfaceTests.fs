module Fuaran.Core.Tests.WireSurfaceTests

open System
open System.IO
open System.Security.Cryptography
open System.Text
open Microsoft.FSharp.Reflection
open Expecto
open Fuaran.Core

let private isGeneric (def: Type) (t: Type) =
    t.IsGenericType && t.GetGenericTypeDefinition() = def

let private isOption = isGeneric typedefof<option<_>>
let private isList = isGeneric typedefof<list<_>>
let private isMap = isGeneric typedefof<Map<_, _>>
let private isSet = isGeneric typedefof<Set<_>>

let private isDocUnion (t: Type) =
    FSharpType.IsUnion(t, true) && not (isOption t) && not (isList t)

let private componentTypes (t: Type) : Type list =
    if t.IsArray then
        [ t.GetElementType() ]
    elif isOption t || isList t || isMap t || isSet t then
        t.GetGenericArguments() |> Array.toList
    elif FSharpType.IsTuple t then
        FSharpType.GetTupleElements t |> Array.toList
    elif FSharpType.IsRecord(t, true) then
        FSharpType.GetRecordFields(t, true) |> Array.map _.PropertyType |> Array.toList
    elif FSharpType.IsUnion(t, true) then
        FSharpType.GetUnionCases(t, true)
        |> Array.collect (fun c -> c.GetFields() |> Array.map _.PropertyType)
        |> Array.toList
    else
        []

let private reachableAvoiding (avoid: Type list) (t: Type) : Type list =
    let seen = Collections.Generic.HashSet<Type>(avoid)
    let found = ResizeArray<Type>()

    let rec walk (x: Type) =
        if seen.Add x then
            if isDocUnion x then
                found.Add x

            for c in componentTypes x do
                walk c

    walk t
    List.ofSeq found

let private reachableUnions (t: Type) : Type list = reachableAvoiding [] t

let private reachableUnionSets (t: Type) : Type list =
    let seen = Collections.Generic.HashSet<Type>()
    let found = ResizeArray<Type>()

    let rec walk (x: Type) =
        if seen.Add x then
            if isSet x && isDocUnion (x.GetGenericArguments()[0]) then
                found.Add x

            for c in componentTypes x do
                walk c

    walk t
    List.ofSeq found

let private mentions (avoid: Type list) (t: Type) : bool =
    let seen = Collections.Generic.HashSet<Type>()

    let rec walk (x: Type) =
        List.contains x avoid || (seen.Add x && componentTypes x |> List.exists walk)

    walk t

let private reaches (avoid: Type list) (goal: Type) (t: Type) : bool =
    t = goal || (reachableAvoiding avoid t |> List.contains goal)

type private SetShape =
    | OneMember
    | NoMembers
    | TwoMembers

let private setShapeName =
    function
    | OneMember -> "one"
    | NoMembers -> "empty"
    | TwoMembers -> "two"

let rec private build
    (shape: SetShape)
    (target: (Type * UnionCaseInfo) option)
    (log: ResizeArray<Type * string>)
    (stack: Type list)
    (t: Type)
    : obj =
    let recur = build shape target log (t :: stack)

    if t = typeof<string> then
        box "s"
    elif t = typeof<int> then
        box 1
    elif t = typeof<int64> then
        box 1L
    elif t = typeof<float> then
        box 1.5
    elif t = typeof<decimal> then
        box 1.5m
    elif t = typeof<bool> then
        box true
    elif t = typeof<byte> then
        box 1uy
    elif t = typeof<unit> then
        box ()
    elif isOption t then
        let cases = FSharpType.GetUnionCases t
        FSharpValue.MakeUnion(cases[1], [| recur (t.GetGenericArguments()[0]) |])
    elif isList t then
        let cases = FSharpType.GetUnionCases t
        let empty = FSharpValue.MakeUnion(cases[0], [||])
        FSharpValue.MakeUnion(cases[1], [| recur (t.GetGenericArguments()[0]); empty |])
    elif t.IsArray then
        let arr = Array.CreateInstance(t.GetElementType(), 1)
        arr.SetValue(recur (t.GetElementType()), 0)
        box arr
    elif isMap t then
        let args = t.GetGenericArguments()
        let tupleT = FSharpType.MakeTupleType args
        let arr = Array.CreateInstance(tupleT, 1)
        arr.SetValue(FSharpValue.MakeTuple([| recur args[0]; recur args[1] |], tupleT), 0)
        Activator.CreateInstance(t, [| box arr |])
    elif isSet t then
        let elemT = t.GetGenericArguments()[0]

        let members =
            match shape, target with
            | NoMembers, Some(u, _) when u = elemT ->
                log.Add(t, setShapeName shape)
                [||]
            | TwoMembers, Some(u, c) when u = elemT ->
                let other =
                    FSharpType.GetUnionCases(u, true) |> Array.find (fun x -> x.Tag <> c.Tag)

                log.Add(t, setShapeName shape)
                [| recur elemT; build shape (Some(u, other)) log (t :: stack) elemT |]
            | _ -> [| recur elemT |]

        let arr = Array.CreateInstance(elemT, members.Length)
        members |> Array.iteri (fun i m -> arr.SetValue(m, i))
        Activator.CreateInstance(t, [| box arr |])
    elif FSharpType.IsTuple t then
        FSharpValue.MakeTuple(FSharpType.GetTupleElements t |> Array.map recur, t)
    elif FSharpType.IsRecord(t, true) then
        let fields =
            FSharpType.GetRecordFields(t, true) |> Array.map (fun p -> recur p.PropertyType)

        FSharpValue.MakeRecord(t, fields, true)
    elif FSharpType.IsUnion(t, true) then
        let cases = FSharpType.GetUnionCases(t, true)

        let fieldTypes (c: UnionCaseInfo) =
            c.GetFields() |> Array.map _.PropertyType

        let case =
            match target with
            | Some(u, c) when u = t && not (List.contains t stack) -> c
            | _ when List.contains t stack ->
                cases
                |> Array.tryFind (fun c -> not (fieldTypes c |> Array.exists (mentions (t :: stack))))
                |> Option.defaultValue cases[0]
            | Some(u, _) ->
                cases
                |> Array.tryFind (fun c -> fieldTypes c |> Array.exists (reaches (t :: stack) u))
                |> Option.defaultValue cases[0]
            | None -> cases[0]

        log.Add(t, case.Name)
        FSharpValue.MakeUnion(case, fieldTypes case |> Array.map recur, true)
    else
        failwithf "no exemplar for %s" t.FullName

let rec private friendly (t: Type) : string =
    if t.IsGenericType then
        let n = t.Name
        let tick = n.IndexOf '`'
        let bare = if tick < 0 then n else n.Substring(0, tick)

        bare
        + "<"
        + (t.GetGenericArguments() |> Array.map friendly |> String.concat ", ")
        + ">"
    else
        t.Name

type internal WireRoot =
    | Derived of
        package: string *
        label: string *
        rootType: Type *
        encode: (obj -> string option) *
        omitted: string list

let private packageOf =
    function
    | Derived(p, _, _, _, _) -> p

let private derived<'T> (package: string) (label: string) (encode: 'T -> string) : WireRoot =
    Derived(package, label, typeof<'T>, (fun o -> Some(encode (unbox<'T> o))), [])

let internal roots: WireRoot list =
    [ derived<Fuaran.Core.Idl.Idl> "Fuaran.Core.Idl" "artifact" Fuaran.Core.Idl.Artifact.render
      derived<Fuaran.Core.Idl.SupportDocument>
          "Fuaran.Core.Idl.Codegen"
          "supportArtifact"
          Fuaran.Core.Idl.SupportArtifact.render ]

let internal notWire: (string * string) list =
    [ "Fuaran.Core.Idl.Cli", "a command-line host over Fuaran.Core.Idl; it emits through it"
      "Fuaran.Core.Idl.Grammar",
      "compiles CheckedIdl + SymbolTable into target constrained-decoding grammars (strict JSON Schema, GBNF, XGrammar, LLGuidance); defines no Fuaran wire artifact of its own" ]

let internal documentsOf (r: WireRoot) : (string * string) list =
    match r with
    | Derived(_, label, rootType, encode, _) ->
        let emit (name: string) (v: obj) : string option =
            try
                encode v
            with e ->
                failwithf "wire root %s: encoding document `%s` threw — %s" label name e.Message

        let baseLog = ResizeArray()

        let baseDoc =
            match emit label (build OneMember None baseLog [] rootType) with
            | Some text -> label, text
            | None -> failwithf "wire root %s: its base document was not written" label

        let perCase =
            [ for u in reachableUnions rootType |> List.sortBy friendly do
                  for c in FSharpType.GetUnionCases(u, true) do
                      let log = ResizeArray()
                      let v = build OneMember (Some(u, c)) log [] rootType
                      let name = sprintf "%s / %s.%s" label (friendly u) c.Name

                      match emit name v with
                      | Some text -> yield name, text
                      | None -> () ]

        let perSetShape =
            [ for st in
                  reachableUnionSets rootType
                  |> List.sortBy (fun st -> friendly (st.GetGenericArguments()[0])) do
                  let u = st.GetGenericArguments()[0]
                  let first = FSharpType.GetUnionCases(u, true)[0]

                  for shape in [ NoMembers; TwoMembers ] do
                      let log = ResizeArray()
                      let v = build shape (Some(u, first)) log [] rootType
                      let name = sprintf "%s / Set<%s>.%s" label (friendly u) (setShapeName shape)

                      match emit name v with
                      | Some text -> yield name, text
                      | None -> () ]

        baseDoc :: perCase @ perSetShape

type internal WireDoc =
    { Name: string
      Hash: string
      Canonical: string }

let private sha256 (s: string) =
    use h = SHA256.Create()

    "sha256:"
    + (h.ComputeHash(Encoding.UTF8.GetBytes s)
       |> Array.map (fun b -> b.ToString "x2")
       |> String.concat "")

let internal toDoc (name: string, emitted: string) : WireDoc =
    { Name = name
      Hash = sha256 emitted
      Canonical =
        match Json.parse emitted with
        | Ok v -> Canonical.write Rendering.CrossHost v
        | Error _ -> "!unparsed" }

let internal renderPackage (package: string) : WireDoc list =
    roots
    |> List.filter (fun r -> packageOf r = package)
    |> List.collect documentsOf
    |> List.map toDoc
    |> List.sortWith (fun a b -> String.CompareOrdinal(a.Name, b.Name))

let internal wirePackages () : string list =
    roots |> List.map packageOf |> List.distinct |> List.sort

let internal wireDir () : string =
    Snapshots.repoFile (Path.Combine("api", "wire"))

let internal wirePath (package: string) : string =
    Path.Combine(wireDir (), package + ".txt")

[<Literal>]
let private statedPrefix = "# class since "

let internal renderBaseline (package: string) (stated: string) (docs: WireDoc list) : string =
    let header =
        [ sprintf "# Wire-surface baseline for %s — GENERATED, do not edit." package
          "# The canonical bytes of a document set reaching every member and discriminator this package emits:"
          "# one line per document — name, sha256 of the emitted bytes, the document rendered canonically."
          "# Regenerate with:"
          "#   CORE_APPROVE_WIRE=1 dotnet run --project tests/Fuaran.Core.Idl.Tests"
          statedPrefix + stated ]

    let lines =
        docs |> List.map (fun d -> sprintf "doc\t%s\t%s\t%s" d.Name d.Hash d.Canonical)

    String.concat "\n" (header @ lines) + "\n"

let internal parseDocs (text: string) : WireDoc list =
    text.Replace("\r\n", "\n").Split('\n')
    |> Array.toList
    |> List.choose (fun l ->
        match l.Split('\t') with
        | [| "doc"; name; hash; canonical |] ->
            Some
                { Name = name
                  Hash = hash
                  Canonical = canonical }
        | _ -> None)

let internal parseStated (text: string) : string option =
    text.Replace("\r\n", "\n").Split('\n')
    |> Array.tryFind (fun l -> l.StartsWith(statedPrefix, StringComparison.Ordinal))
    |> Option.map (fun l -> l.Substring statedPrefix.Length)

[<Tests>]
let tests =
    testList
        "WireSurface"
        [ test "every packable package is either a wire root or explicitly listed in notWire" {
              let root = Snapshots.repoFile ""
              let packable = Roster.derive root |> List.map _.PackageId |> Set.ofList
              let withWire = wirePackages () |> Set.ofList
              let withoutWire = notWire |> List.map fst |> Set.ofList
              Expect.isEmpty (Set.intersect withWire withoutWire) "no package is in both wire roots and notWire"
              Expect.equal (Set.union withWire withoutWire) packable "wire roots + notWire cover the packable roster"
          }

          for pkg in wirePackages () do
              test (sprintf "%s wire surface matches committed api/wire/%s.txt" pkg pkg) {
                  let path = wirePath pkg
                  let freshDocs = renderPackage pkg

                  let stated =
                      if File.Exists path then
                          parseStated (File.ReadAllText path) |> Option.defaultValue "v0.48.0: unchanged"
                      else
                          "v0.48.0: unchanged"

                  let rendered = renderBaseline pkg stated freshDocs
                  Approval.requireMatched Approval.Wire (wirePackages ())
                  Approval.write Approval.Wire pkg path rendered |> ignore
                  Expect.isTrue (File.Exists path) (sprintf "api/wire/%s.txt exists" pkg)
                  let committedDocs = parseDocs (File.ReadAllText path)
                  Expect.equal freshDocs committedDocs (sprintf "api/wire/%s.txt matches emitted wire surface" pkg)
              } ]
