module Fuaran.Core.Tests.IdlCheckedVocabularyTests

open System
open System.Reflection
open Expecto
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types

// ---------------------------------------------------------------------------
// Revision 877 (DECISIONS.md D310) — every generator entry takes a checked vocabulary.
//
// `CheckedIdl` is a vocabulary the declaration check admitted. `Declare.check` is its one constructor,
// defined over `Declare.errors`, so the two answer one analysis. Every entry of `Gen` and `FStarTarget`
// takes one and none takes an `Idl`, so a vocabulary the check refuses has no public route to generated
// text, and the check runs once for a vocabulary however many targets it is generated for.
// ---------------------------------------------------------------------------

/// Every vocabulary the fixtures library commits: each static value of type `Idl` it declares.
let private committed: (string * Idl) list =
    [ for t in Assembly.GetExecutingAssembly().GetTypes() do
          if
              not (t.Name.EndsWith("Tests", StringComparison.Ordinal))
              && not (t.FullName.Contains "+")
          then
              for p in t.GetProperties(BindingFlags.Static ||| BindingFlags.Public ||| BindingFlags.NonPublic) do
                  if p.PropertyType = typeof<Idl> && p.GetIndexParameters().Length = 0 then
                      yield t.FullName + "." + p.Name, p.GetValue null :?> Idl ]

let private kindField (tag: string) (name: string) (change: IdlField -> IdlField) (v: Idl) =
    { v with
        Kinds =
            v.Kinds
            |> List.map (fun k ->
                if k.Tag = tag then
                    { k with
                        Fields = k.Fields |> List.map (fun f -> if f.Name = name then change f else f) }
                else
                    k) }

/// The three vocabularies the check refuses and, before Revision 877, an entry still generated text for:
/// an alias spelt as a key its object already carries, a declared default that is not canonical, and a
/// host-only member that is not typed `TFn`.
let private refused: (string * Idl) list =
    let mini = MiniIdl.miniIdl
    let first = mini.Kinds |> List.find (fun k -> k.Fields.Length >= 2)
    let field = first.Fields.Head
    let other = first.Fields |> List.item 1

    [ "an alias spelt as a key its object carries",
      kindField first.Tag field.Name (fun f -> { f with Aliases = [ other.Name ] }) mini
      "a declared default that is not canonical",
      kindField
          "Place"
          "spot"
          (fun f ->
              { f with
                  Opt = OmitDefault(VRecord [ "t", VStr "b" ]) })
          CanonicalFormHostsIdl.proved
      "a host-only member not typed TFn", kindField first.Tag field.Name (fun f -> { f with Opt = HostOnly }) mini ]

/// The public types of the two assemblies a vocabulary reaches a generator through. The command-line
/// tool's assembly exports its entry point alone.
let private surface: Type list =
    [ typeof<Idl>.Assembly; typeof<VectorModel>.Assembly ]
    |> List.collect (fun a -> a.GetExportedTypes() |> List.ofArray)

let rec private mentions (target: Type) (t: Type) : bool =
    t = target
    || (t.IsArray && mentions target (t.GetElementType()))
    || (t.IsGenericType && t.GetGenericArguments() |> Array.exists (mentions target))

let private publicMethods (t: Type) =
    t.GetMethods(
        BindingFlags.Public
        ||| BindingFlags.Static
        ||| BindingFlags.Instance
        ||| BindingFlags.DeclaredOnly
    )

/// Whether a member's answer carries generated text: a string, or a `Result` whose success value holds one
/// (a module, a schema, or the named schemas of a contract).
let private isText (t: Type) : bool =
    let rec holdsText (t: Type) =
        t = typeof<string>
        || (t.IsGenericType && t.GetGenericArguments() |> Array.exists holdsText)

    if t.IsGenericType && t.GetGenericTypeDefinition() = typedefof<Result<_, _>> then
        holdsText (t.GetGenericArguments().[0])
    else
        holdsText t

[<Tests>]
let tests =
    testList
        "Revision 877 — every generator entry takes a checked vocabulary"
        [ testCase "the check and the fault list are one analysis, on every committed vocabulary and three refused ones"
          <| fun _ ->
              Expect.isGreaterThan committed.Length 20 "the reflection finds the committed vocabularies"

              for name, idl in committed @ refused do
                  match Declare.check idl, Declare.errors idl with
                  | Ok admitted, [] ->
                      Expect.equal admitted.Idl idl (name + ": the admitted vocabulary is the one given")
                  | Error faults, (_ :: _ as errors) ->
                      Expect.equal faults errors (name + ": the check refuses with every fault the list names")
                  | verdict, errors ->
                      failtestf "%s: the check answers %A where the fault list holds %d" name verdict errors.Length

              for name, idl in refused do
                  Expect.isError (Declare.check idl) (name + ": the check refuses it")

          testCase "go-red: a vocabulary the check refuses reaches no entry, which before took it and emitted"
          <| fun _ ->
              // Each of the three emitted through at least one entry at the base tree (the premise record of
              // Revision 877). An `Idl` is not a `CheckedIdl`, so no entry can be handed one: the route that
              // emitted is now the check, which refuses it.
              for name, idl in refused do
                  match Declare.check idl with
                  | Ok admitted -> failtestf "%s: admitted, so %A could reach an entry" name (Gen.fsharpTypes admitted)
                  | Error faults -> Expect.isNonEmpty faults (name + ": refused, naming its faults")

          testCase "no public member that answers generated text takes an Idl, and none takes a type holding one"
          <| fun _ ->
              // Three members of the generator assembly take an `Idl` and answer no generated text: the value
              // hardener, its policy check, and the instance differ.
              let takesIdl =
                  [ for t in surface do
                        for m in publicMethods t do
                            if
                                m.GetParameters()
                                |> Array.exists (fun p -> mentions typeof<Idl> p.ParameterType)
                            then
                                yield t, m ]

              let emitting =
                  takesIdl
                  |> List.filter (fun (t, m) -> t.Assembly = typeof<VectorModel>.Assembly && isText m.ReturnType)
                  |> List.map (fun (t, m) -> t.FullName + "." + m.Name)

              Expect.equal emitting [] "no generator member that answers text takes an Idl"

              let generatorTakesIdl =
                  takesIdl
                  |> List.filter (fun (t, _) -> t.Assembly = typeof<VectorModel>.Assembly)
                  |> List.map (fun (t, m) -> t.FullName + "." + m.Name)
                  |> List.distinct
                  |> List.sort

              Expect.equal
                  generatorTakesIdl
                  [ "Fuaran.Core.Idl.Diff.ofValues"
                    "Fuaran.Core.Idl.Trust.checkHardenPolicy"
                    "Fuaran.Core.Idl.Trust.harden" ]
                  "the generator members that take an Idl are the three that emit no text"

              let holding =
                  [ for t in surface do
                        for p in t.GetProperties() do
                            if t.Assembly <> typeof<Idl>.Assembly && mentions typeof<Idl> p.PropertyType then
                                yield t.FullName + "." + p.Name ]

              Expect.isEmpty holding "no public type of the generator holds an Idl an entry could be handed"

          testCase "the check is the only constructor: no public constructor, copy, creator or setter"
          <| fun _ ->
              let t = typeof<CheckedIdl>

              Expect.isEmpty
                  (t.GetConstructors(BindingFlags.Public ||| BindingFlags.Instance ||| BindingFlags.Static))
                  "no public constructor"

              Expect.isEmpty
                  (t.GetProperties(BindingFlags.Public ||| BindingFlags.Instance ||| BindingFlags.Static)
                   |> Array.filter (fun p -> p.CanWrite || p.Name <> "Idl")
                   |> Array.map _.Name)
                  "one public property, the vocabulary for reading, and it cannot be set"

              Expect.isEmpty
                  (t.GetMethods(BindingFlags.Public ||| BindingFlags.Static ||| BindingFlags.DeclaredOnly)
                   |> Array.map _.Name)
                  "no public static creator on the type"

              // Every public member that answers a `CheckedIdl` reaches it through `Declare.check`: the check
              // itself, the four readers of a vocabulary document, a delta applied to a checked vocabulary, and
              // the vocabulary a contract's types derive (each a new value, checked where it is made).
              let minting =
                  [ for t in surface do
                        for m in publicMethods t do
                            if
                                mentions typeof<CheckedIdl> m.ReturnType
                                && not (m.IsSpecialName && m.Name.StartsWith "get_")
                                && m.DeclaringType <> typeof<CheckedIdl>
                            then
                                yield t.FullName + "." + m.Name ]
                  |> List.distinct
                  |> List.sort

              Expect.equal
                  minting
                  [ "Fuaran.Core.Idl.Artifact.ofJson"
                    "Fuaran.Core.Idl.Artifact.ofJsonDetailed"
                    "Fuaran.Core.Idl.Artifact.parse"
                    "Fuaran.Core.Idl.Artifact.parseDetailed"
                    "Fuaran.Core.Idl.Declare.check"
                    "Fuaran.Core.Idl.FStarTarget.contractTypes"
                    "Fuaran.Core.Idl.ProposalModule.applyDelta" ]
                  "the members that answer a checked vocabulary are the check and the routes through it"

          testCase "the generator asks the check nowhere: one value, five targets, one check"
          <| fun _ ->
              // The one check is the value's construction. No method body of the generator assembly calls a
              // member of the declaration check except `contractTypes`, which checks the vocabulary it derives.
              let generator = typeof<VectorModel>.Assembly
              let declare = typeof<CheckedIdl>.Assembly.GetType "Fuaran.Core.Idl.Declare"

              let checks =
                  set
                      [ "check"
                        "errors"
                        "layoutErrors"
                        "wireShapeErrors"
                        "enumWireErrors"
                        "hostedWireErrors" ]

              let callers =
                  [ for t in generator.GetTypes() do
                        for m in
                            t.GetMethods(
                                BindingFlags.Public
                                ||| BindingFlags.NonPublic
                                ||| BindingFlags.Static
                                ||| BindingFlags.Instance
                                ||| BindingFlags.DeclaredOnly
                            ) do
                            match m.GetMethodBody() with
                            | null -> ()
                            | body ->
                                let il = body.GetILAsByteArray()

                                for i in 0 .. il.Length - 5 do
                                    // call (0x28) and callvirt (0x6F), each followed by a method token.
                                    if il[i] = 0x28uy || il[i] = 0x6Fuy then
                                        let token = BitConverter.ToInt32(il, i + 1)

                                        match
                                            (try
                                                Some(m.Module.ResolveMethod token)
                                             with _ ->
                                                 None)
                                        with
                                        | Some called when called.DeclaringType = declare && checks.Contains called.Name ->
                                            yield t.FullName + "." + m.Name + " -> " + called.Name
                                        | _ -> () ]
                  |> List.distinct

              Expect.isNotNull declare "the declaration check's module is found"

              Expect.all
                  callers
                  (fun c -> c.StartsWith "Fuaran.Core.Idl.FStarTarget" && c.EndsWith "-> check")
                  (sprintf "only contractTypes asks the check, of the vocabulary it derives: %A" callers)

              Expect.isNonEmpty callers "go-red: the scan finds contractTypes' check of its derived vocabulary"

              let vocabulary = checkedOf ScoreDomainIdl.scoreIdl
              let tags = vocabulary.Idl.Kinds |> List.map _.Tag

              let proofKinds =
                  FStarTarget.partition vocabulary
                  |> List.filter _.Refusal.IsNone
                  |> List.map _.Tag

              for name, generated in
                  [ "F#", Gen.fsharpModule "Score.Generated" vocabulary tags
                    "TypeScript", Gen.typescriptModule vocabulary tags
                    "TypeScript declarations", Gen.typescriptDeclarations vocabulary tags
                    "JSON Schema", Gen.jsonSchema vocabulary
                    "F*", FStarTarget.vocabularyModule "ScoreModel" vocabulary proofKinds ] do
                  Expect.isOk generated (name + ": the one checked value generates") ]
