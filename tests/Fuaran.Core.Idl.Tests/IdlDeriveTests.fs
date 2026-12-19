module Fuaran.Core.Tests.IdlDeriveTests

// ---------------------------------------------------------------------------
// Revision 374 — the structural derivations the F# generator emits on request.
//
// Three kinds of evidence, in this order:
//   1. OPT-IN. Requesting nothing is the generator every vocabulary already had, byte for byte,
//      on every vocabulary this repository generates; and the committed derivations module is
//      exactly what the generator emits (the drift guard).
//   2. THE KEYED GO-RED. A case table whose entries carry nodes: the unkeyed witness's walk does
//      not reach them (the defect the generated `nodeWitness` was recorded with), the generated
//      `keyedWitness` does, and a keyed witness that declares nothing is refused by the same
//      predicate — so the predicate can tell the two apart.
//   3. LAWS over the COMPILED module (`DeriveGenerated.fs`): `withChildren (children n) n = n`,
//      the keyed rebuild is arity-preserving, `mapMsg id = id` and `mapMsg` reaches every handler,
//      `Rule.fold` visits exactly what a hand walk does, the slot enumerators, the projections, the
//      default records and the constants say what the vocabulary declares.
// Plus the refusals, and expressibility for the other non-UI vocabularies.
//
// Trees with handlers carry no structural equality (a closure has none), so a tree is compared
// through its canonical encoding, which is what the wire can tell apart.
// ---------------------------------------------------------------------------

open System.IO
open Expecto
open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types
open Fuaran.Core.Tests.DeriveGenerated

let private idw: IdWitness<string> =
    { ToString = id
      OfString = id
      Equals = (=) }

let private owner (name: string) : Owner =
    { Name = Some name
      Priority = Priority.High }

let private leaf (id: string) : Node<string> = mkNote id

/// A tree touching every node position: structural children, a case table, an optional node, a
/// map of nodes and the envelope's annotation.
let private sample () : Node<string> =
    let rule =
        Rule.AllOf
            [ Rule.Equals("k", "v")
              Rule.Not(Rule.Maybe(Some Rule.Always))
              Rule.Guarded
                  { Rule = Rule.Named(Map.ofList [ "a", Rule.Always; "b", Rule.Maybe None ])
                    Note = None } ]

    let choice =
        mkChoice
            "choice"
            [ { Label = "first"
                Body = leaf "case-1" }
              { Label = "second"
                Body = leaf "case-2" } ]
            (leaf "otherwise")
            rule

    let task =
        { mkTask
              "task"
              "review"
              Rule.Always
              (Trigger.Timer(owner "ops", 5, (fun i -> sprintf "tick %d" i)))
              (Map.ofList [ "x", leaf "extra-x"; "y", leaf "extra-y" ])
              (owner "lead") with
            Annotation = Some(leaf "task-note") }

    let task =
        match task.Kind with
        | NodeKind.Task s ->
            { task with
                Kind = NodeKind.Task { s with Hint = Some(leaf "hint") } }
        | _ -> task

    mkSection "root" "plan" [ choice; task; leaf "tail" ]

let private enc (n: Node<'Msg>) = encodeNode n

let private sortedIds (xs: string list) = List.sort xs

/// The go-red's predicate: every case-table body id is reached by the walk the witnesses derive.
let private reachesCaseTable (keyw: KeyedWitness<Node<string>, string>) (root: Node<string>) : bool =
    let reached = Tree.idsKeyed nodeWitness keyw root |> Set.ofList
    [ "case-1"; "case-2" ] |> List.forall reached.Contains

/// A keyed witness declaring no keyed position — the state before this phase.
let private noKeyed: KeyedWitness<Node<string>, string> =
    { Surface = "none"
      KeyedChildren = fun _ -> []
      ReplaceKeyedChildren = fun n _ -> n
      PlaceKeyedChild = fun _ _ -> None
      IdsUnique = fun _ -> true }

/// Every Rule a hand walk visits, in preorder.
let rec private handRules (r: Rule) : Rule list =
    r
    :: match r with
       | Rule.AllOf rs -> List.collect handRules rs
       | Rule.Not x -> handRules x
       | Rule.Maybe(Some x) -> handRules x
       | Rule.Maybe None -> []
       | Rule.Guarded g -> handRules g.Rule
       | Rule.Named m -> m |> Map.toList |> List.collect (snd >> handRules)
       | Rule.Always
       | Rule.Equals _ -> []

/// The in-repository vocabularies the generator emits, under the support each is emitted with.
let private vocabularies () : (string * GenSupport * Idl) list =
    let decodeIdl, _, _ = DecodeVectorsIdl.current ()

    [ "mini", GenSupport.Empty, MiniIdl.miniIdl
      "doc", GenSupport.Empty, SecondDomainIdl.docIdl
      "score", GenSupport.Empty, ScoreDomainIdl.scoreIdl
      "reference", ReferenceIdl.support.Support, ReferenceIdl.refIdl
      "decode-vectors", GenSupport.Empty, decodeIdl
      "refusal-corners", GenSupport.Empty, RefusalCornersIdl.idl
      "derive", GenSupport.Empty, DeriveIdl.deriveIdl ]

let private tags (idl: Idl) = idl.Kinds |> List.map _.Tag

let private refusedAs (r: Result<string, CodegenError>) : string =
    match r with
    | Error(CodegenError.UnsupportedConstruct(construct, _, _)) -> construct
    | Error e -> failtestf "expected UnsupportedConstruct, got %A" e
    | Ok _ -> failtest "expected a refusal, got a module"

let private derive (ds: Derivation list) (idl: Idl) =
    Gen.fsharpModuleDerived GenSupport.Empty ds "Probe" (checkedOf idl) (tags idl)

/// The derivations vocabulary with a handler whose signature takes the message — contravariant.
let private contravariantIdl =
    { DeriveIdl.deriveIdl with
        Unions =
            DeriveIdl.deriveIdl.Unions
            |> List.map (fun u ->
                if u.Name <> "Trigger" then
                    u
                else
                    { u with
                        Cases =
                            u.Cases
                            @ [ { Hosted = None
                                  Tag = "Echo"
                                  Fields =
                                    [ { Name = "back"
                                        Type =
                                          TFn
                                              { FSharp = "'Msg -> string"
                                                TypeScript = "(m: Msg) => string"
                                                Placeholder = "(fun (_: obj) -> \"\")" }
                                        Opt = Required
                                        Aliases = []
                                        Keyed = false
                                        Presence = None
                                        Annotations = Annotations.Empty } ]
                                  Annotations = Annotations.Empty } ] }) }

[<Tests>]
let tests =
    testList
        "Revision 374 - structural derivations"
        [ testList
              "opt-in"
              [ testCase "requesting nothing emits fsharpModuleWith byte for byte, on every vocabulary here" (fun _ ->
                    for name, sup, idl in vocabularies () do
                        let plain = Gen.fsharpModuleWith sup ("M." + name) (checkedOf idl) (tags idl)

                        let derived =
                            Gen.fsharpModuleDerived sup [] ("M." + name) (checkedOf idl) (tags idl)

                        Expect.equal derived plain (sprintf "%s: an empty request changed the emission" name))

                testCase "the committed DeriveGenerated.fs is what the generator emits (byte for byte)" (fun _ ->
                    let generated =
                        match DeriveIdl.generate () with
                        | Ok s -> s
                        | Error e -> failtestf "codegen refused the derivations vocabulary: %A" e

                    let path = Snapshots.repoFile DeriveIdl.generatedFile

                    Approval.write Approval.Regen Approval.Regenerated.Derive path generated
                    |> ignore

                    Expect.equal
                        generated
                        (File.ReadAllText path)
                        "regenerate with: dotnet run --project tools/Fuaran.Core.Tools -- render generated")

                testCase "a derived member is appended, never interleaved: the plain module is a prefix" (fun _ ->
                    let plain =
                        Gen.fsharpModuleWith
                            GenSupport.Empty
                            "M"
                            (checkedOf DeriveIdl.deriveIdl)
                            (tags DeriveIdl.deriveIdl)

                    let derived =
                        derive [ Derivation.VocabularyConstants; Derivation.DefaultRecords ] DeriveIdl.deriveIdl

                    match plain, derived with
                    | Ok p, Ok d ->
                        // Below the stamp (Revision 505): the emission hash moves with the appended members.
                        Expect.isTrue
                            ((Snapshots.unstamped d)
                                .Replace("module Probe", "module M")
                                .StartsWith(Snapshots.unstamped p))
                            "prefix"
                    | _ -> failtest "both emissions should succeed") ]

          testList
              "keyed positions (go-red)"
              [ testCase "RED: the structural witness's walk does not reach a case table's entries" (fun _ ->
                    let ids = Tree.ids nodeWitness (sample ()) |> Set.ofList
                    Expect.isFalse (ids.Contains "case-1") "the unkeyed walk reaches no case-table body"
                    Expect.isFalse (reachesCaseTable noKeyed (sample ())) "a witness declaring no keyed position fails")

                testCase
                    "GREEN: the generated keyed witness enumerates the case table and every keyed position"
                    (fun _ ->
                        let root = sample ()
                        Expect.isTrue (reachesCaseTable keyedWitness root) "case-table bodies reached"

                        let all = Tree.idsKeyed nodeWitness keyedWitness root |> sortedIds

                        let expected =
                            [ "root"
                              "choice"
                              "case-1"
                              "case-2"
                              "otherwise"
                              "task"
                              "hint"
                              "extra-x"
                              "extra-y"
                              "task-note"
                              "tail" ]
                            |> sortedIds

                        Expect.equal all expected "the keyed walk reaches every declared node position")

                testCase "withKeyedChildren (keyedChildren n) n = n, and the rebuild is arity-preserving" (fun _ ->
                    let root = sample ()

                    for n in Tree.preorderKeyed nodeWitness keyedWitness root do
                        Expect.equal (enc (withKeyedChildren (keyedChildren n) n)) (enc n) "identity rebuild"

                        let fresh = keyedChildren n |> List.mapi (fun i _ -> leaf (sprintf "fresh-%d" i))

                        Expect.equal
                            (keyedChildren (withKeyedChildren fresh n) |> List.map _.Id)
                            (fresh |> List.map _.Id)
                            "the keyed positions hold exactly the new list"

                        Expect.equal
                            (children (withKeyedChildren fresh n) |> List.map _.Id)
                            (children n |> List.map _.Id)
                            "the structural children are untouched")

                testCase "IdsUnique refuses an id placed in a keyed position, and wellFormedKeyed agrees" (fun _ ->
                    let root = sample ()
                    Expect.isTrue (keyedWitness.IdsUnique root) "the sample is unique"

                    let choice =
                        Tree.preorderKeyed nodeWitness keyedWitness root
                        |> List.find (fun n -> n.Id = "choice")

                    match keyedWitness.PlaceKeyedChild choice "tail" with
                    | None -> failtest "a case table with entries has a position to place into"
                    | Some placed ->
                        let tree =
                            withChildren
                                (children root |> List.map (fun c -> if c.Id = "choice" then placed else c))
                                root

                        Expect.isFalse (keyedWitness.IdsUnique tree) "the duplicate in the case table is seen"

                        Expect.equal
                            (Tree.wellFormedKeyed nodeWitness keyedWitness idw tree)
                            (Tree.RepeatedId "tail")
                            "the engine's keyed verdict names it"

                        Expect.equal
                            (Tree.wellFormed nodeWitness idw tree)
                            Tree.Structural
                            "the unkeyed verdict cannot")

                testCase "the generated keyed witness is certified by the kit's keyedChildrenLawsAt" (fun _ ->
                    // Trees drawn with a case table of 0..3 entries and a sometimes-present hint,
                    // so the laws meet keyed positions both held and absent.
                    let tree (r: ConfRng.T) =
                        let entries, r = ConfRng.intBelow 4 r
                        let withHint, r = ConfRng.intBelow 2 r

                        let choice =
                            mkChoice
                                "c"
                                [ for i in 1..entries ->
                                      { Label = string i
                                        Body = leaf (sprintf "c-%d" i) } ]
                                (leaf "c-else")
                                Rule.Always

                        let task: Node<string> =
                            { mkTask "t" "t" Rule.Always (Trigger.Manual "m") Map.empty (owner "o") with
                                Annotation = (if withHint = 1 then Some(leaf "t-note") else None) }

                        mkSection "r" "r" [ choice; task ], r

                    let gen: OpGen<Node<string>, string> =
                        { Tree = tree
                          FreshNode =
                            fun used r ->
                                let n, r = ConfRng.intBelow 1000000 r

                                let id =
                                    Seq.initInfinite (fun i -> sprintf "fresh-%d-%d" n i)
                                    |> Seq.find (used.Contains >> not)

                                leaf id, r
                          CanHold = None }

                    let results =
                        Conformance.keyedChildrenLawsAt keyedWitness nodeWitness idw gen 374 200

                    let failed = results |> List.filter (fun r -> not r.Passed)
                    Expect.isEmpty (failed |> List.map (fun r -> r.Law, r.Counterexample)) "every keyed law holds")

                testCase "a node with no keyed position has nowhere to place one" (fun _ ->
                    Expect.isNone (keyedWitness.PlaceKeyedChild (leaf "n") "x") "a note holds no keyed position") ]

          testList
              "structural access"
              [ testCase "withChildren (children n) n = n for every node of the sample" (fun _ ->
                    for n in Tree.preorderKeyed nodeWitness keyedWitness (sample ()) do
                        Expect.equal (enc (withChildren (children n) n)) (enc n) n.Id)

                testCase "wireTag is the encoded discriminator, and allWireTags is the kind set in order" (fun _ ->
                    Expect.equal allWireTags (DeriveIdl.deriveIdl.Kinds |> List.map _.Tag) "declaration order"

                    for n in Tree.preorderKeyed nodeWitness keyedWitness (sample ()) do
                        Expect.stringContains (enc n) (sprintf "\"$type\":\"%s\"" (wireTag n)) n.Id
                        Expect.equal (nodeWitness.KindTag n) (wireTag n) "the witness is built on it") ]

          testList
              "slots, map, fold, projections, defaults, constants"
              [ testCase "slotsOfRule and slotsOfOwner list the fields declared at each type" (fun _ ->
                    let nodes = Tree.preorderKeyed nodeWitness keyedWitness (sample ())
                    let byId i = nodes |> List.find (fun n -> n.Id = i)
                    Expect.equal (slotsOfRule (byId "choice") |> List.map fst) [ "rule" ] "choice"
                    Expect.equal (slotsOfRule (byId "task") |> List.map fst) [ "due" ] "task"
                    Expect.isEmpty (slotsOfRule (byId "tail")) "a note holds no rule"
                    Expect.equal (slotsOfOwner (byId "task")) [ "owner", owner "lead" ] "task owner"
                    Expect.isEmpty (slotsOfOwner (byId "root")) "an absent optional owner is no slot")

                testCase "mapMsg id = id, and mapMsg reaches every handler" (fun _ ->
                    let root = sample ()
                    Expect.equal (enc (mapMsg id root)) (enc root) "map id = id"

                    let mapped: Node<int> = mapMsg String.length root

                    let fired =
                        Tree.preorderKeyed nodeWitness keyedWitness mapped
                        |> List.choose (fun n ->
                            match n.Kind with
                            | NodeKind.Task s ->
                                match s.Trigger with
                                | Trigger.Timer(_, _, fire) -> Some(fire 12)
                                | _ -> None
                            | _ -> None)

                    Expect.equal fired [ String.length "tick 12" ] "the handler's message is rewritten")

                testCase "Rule.fold visits exactly the nested values a hand walk does, in preorder" (fun _ ->
                    let rule =
                        Rule.AllOf
                            [ Rule.Not(Rule.Equals("a", "b"))
                              Rule.Maybe(Some(Rule.AllOf [ Rule.Always ]))
                              Rule.Guarded
                                  { Rule = Rule.Not Rule.Always
                                    Note = Some "n" }
                              Rule.Named(Map.ofList [ "z", Rule.Always; "y", Rule.Maybe None ]) ]

                    let folded = Rule.fold (fun acc r -> r :: acc) [] rule |> List.rev
                    Expect.equal folded (handRules rule) "same values, same order")

                testCase "a projection answers where the case carries the field" (fun _ ->
                    Expect.equal (Trigger.owner (Trigger.Timer(owner "a", 1, ignore))) (Some(owner "a")) "timer"
                    Expect.equal (Trigger.owner (Trigger.Manual "m")) None "manual carries none"
                    Expect.equal (Measure.amount (Measure.Days 2.5)) 2.5 "every case carries amount")

                testCase "the default records are the values the smart constructors fill" (fun _ ->
                    match (mkNote "n": Node<string>).Kind with
                    | NodeKind.Note s -> Expect.equal s defaultNoteSpec "mkNote fills defaultNoteSpec"
                    | _ -> failtest "mkNote builds a note"

                    Expect.equal
                        defaultOwner
                        { Name = None
                          Priority = Priority.Normal }
                        "owner defaults")

                testCase "the constants say what the vocabulary declares" (fun _ ->
                    Expect.equal kindCategories["structure"] (set [ "Section"; "Choice"; "Attempt" ]) "categories"
                    Expect.equal kindFieldNames["Note"] (set [ "text"; "priority" ]) "field names"
                    Expect.equal envelopeFieldNames (set [ "annotation" ]) "envelope"
                    Expect.equal opFieldNames["Move"] (set [ "target"; "index" ]) "ops") ]

          testList
              "refusals and reach"
              [ testCase "a fold over a union that does not recurse is refused" (fun _ ->
                    let c = refusedAs (derive [ Derivation.Fold "Measure" ] DeriveIdl.deriveIdl)
                    Expect.stringContains c "Measure" "names the union")

                testCase "a projection no case carries is refused" (fun _ ->
                    let c =
                        refusedAs (derive [ Derivation.Projections("Trigger", [ "colour" ]) ] DeriveIdl.deriveIdl)

                    Expect.stringContains c "colour" "names the field")

                testCase "a projection whose cases disagree on its type is refused" (fun _ ->
                    let c =
                        refusedAs (derive [ Derivation.Projections("Trigger", [ "fire" ]) ] DeriveIdl.deriveIdl)

                    Expect.stringContains c "different types" "says why")

                testCase "a slot enumerator over an undeclared type is refused" (fun _ ->
                    let c = refusedAs (derive [ Derivation.SlotsOf "Nothing" ] DeriveIdl.deriveIdl)
                    Expect.stringContains c "Nothing" "names the type")

                testCase "a message map over a vocabulary with no message parameter is refused" (fun _ ->
                    refusedAs (derive [ Derivation.MapMsg ] ScoreDomainIdl.scoreIdl) |> ignore)

                testCase "a message map through a contravariant signature is refused" (fun _ ->
                    let c = refusedAs (derive [ Derivation.MapMsg ] contravariantIdl)
                    Expect.stringContains c "'Msg -> string" "names the signature")

                testCase
                    "every derivation but the message map is expressible for the score and document vocabularies"
                    (fun _ ->
                        let common =
                            [ Derivation.StructuralAccess
                              Derivation.KeyedPositions
                              Derivation.VocabularyConstants ]

                        for idl, extra in
                            [ ScoreDomainIdl.scoreIdl, [ Derivation.SlotsOf "Duration"; Derivation.DefaultRecords ]
                              SecondDomainIdl.docIdl, [] ] do
                            match derive (common @ extra) idl with
                            | Ok _ -> ()
                            | Error e -> failtestf "refused: %s" (CodegenError.describe e))

                testCase "no derived identifier, comment or annotation is a user-interface term" (fun _ ->
                    let text = File.ReadAllText(Snapshots.repoFile DeriveIdl.generatedFile)
                    let derived = text.Substring(text.IndexOf "/// The kind's wire tag")

                    // The sweep reads the text it claims to: the vocabulary's own words are found.
                    Expect.isTrue
                        (System.Text.RegularExpressions.Regex.IsMatch(derived, "\\bRule\\b"))
                        "the sweep's matcher finds a word the derived members do contain"

                    for term in
                        [ "UI"
                          "Widget"
                          "Render"
                          "View"
                          "Component"
                          "Binding"
                          "Handler"
                          "Layout"
                          "Screen"
                          "Element" ] do
                        Expect.isFalse
                            (System.Text.RegularExpressions.Regex.IsMatch(
                                derived,
                                "\\b" + term + "\\b",
                                System.Text.RegularExpressions.RegexOptions.IgnoreCase
                            ))
                            (sprintf "the derived members mention '%s'" term)) ] ]

// ---------------------------------------------------------------------------
// Revision 380 — the same derivations in the TypeScript host (`Gen.typescriptModuleDerived`).
//
//   1. OPT-IN. Requesting nothing is `typescriptModule`, byte for byte, on every vocabulary here,
//      and a derived member is appended after the module's members, never interleaved. (The
//      repository commits no generated TypeScript module, so the generator's own plain emission is
//      the oracle the empty request is held to.)
//   2. ADMISSIBILITY IS SHARED. A request the F# path refuses is refused here with the same typed
//      error, and a request it admits is admitted.
//   3. HOST AGREEMENT, under node: on the derivations vocabulary the generated TypeScript and the
//      generated F# answer the same wire tags, children, keyed children, slots, folds,
//      projections, keyed placement, default records and constants for every node of one tree,
//      compared as data.
// ---------------------------------------------------------------------------

/// Run a generated TypeScript module with `harness` appended, under node: its standard output
/// lines, or `None` where node is not on PATH. A failed run fails the test.
let runTsModule (moduleText: string) (harness: string) : string list option =
    let tmp =
        Path.Combine(Path.GetTempPath(), sprintf "fuaran-phase380-ts-%s.mjs" (System.Guid.NewGuid().ToString("N")))

    File.WriteAllText(tmp, moduleText + "\n\n" + harness)

    try
        match ChildProcess.run (ChildProcess.command "node" ("\"" + tmp + "\"")) with
        | Error _ -> None
        | Ok p ->
            if p.Exit <> 0 then
                failtestf "node failed running the generated TS module: %s" p.Stderr

            p.Stdout.Replace("\r\n", "\n").Split('\n')
            |> Array.filter (fun l -> l <> "")
            |> List.ofArray
            |> Some
    finally
        try
            File.Delete tmp
        with _ ->
            ()

/// `key\u0001value` lines as a map.
let lineMap (lines: string list) : Map<string, string> =
    lines
    |> List.map (fun l ->
        let i = l.IndexOf '\u0001'
        l.Substring(0, i), l.Substring(i + 1))
    |> Map.ofList

let private tsDerive (ds: Derivation list) (idl: Idl) =
    Gen.typescriptModuleDerived ds (checkedOf idl) (tags idl)

/// A union value's case name.
let private caseName<'T> (v: 'T) =
    let case, _ =
        Microsoft.FSharp.Reflection.FSharpValue.GetUnionFields(box v, typeof<'T>)

    case.Name

let private flag (b: bool) = if b then "true" else "false"

/// The sample tree with the root's optional owner and estimate present, so every projection and
/// slot answers something.
let private agreementTree () : Node<string> =
    let root = sample ()

    match root.Kind with
    | NodeKind.Section s ->
        { root with
            Kind =
                NodeKind.Section
                    { s with
                        Owner = Some(owner "boss")
                        Estimate = Some(Measure.Hours 2.5) } }
    | _ -> root

/// What the compiled F# module answers, as `key\u0001value` data.
let private fsharpReport (root: Node<string>) : Map<string, string> =
    let ruleTags (r: Rule) =
        Rule.fold (fun acc x -> caseName x :: acc) [] r |> List.rev |> String.concat ","

    let ownerDesc (o: Owner) =
        defaultArg o.Name "-" + "/" + caseName o.Priority

    let ids (ns: Node<string> list) =
        ns |> List.map _.Id |> String.concat ","

    let mapDesc (m: Map<string, Set<string>>) =
        m
        |> Map.toList
        |> List.map (fun (k, s) -> k + "=" + (s |> Set.toList |> String.concat ","))
        |> String.concat ";"

    let nodeLine (n: Node<string>) =
        let projection =
            match n.Kind with
            | NodeKind.Task s ->
                match Trigger.owner s.Trigger with
                | Some o -> ownerDesc o
                | None -> "-"
            | NodeKind.Section s ->
                match s.Estimate with
                | Some m -> string (Measure.amount m)
                | None -> "-"
            | _ -> ""

        let placed =
            match keyedWitness.PlaceKeyedChild n n.Id with
            | Some m -> flag (keyedWitness.IdsUnique m)
            | None -> "none"

        let laws =
            enc (withChildren (children n) n) = enc n
            && enc (withKeyedChildren (keyedChildren n) n) = enc n

        "node " + n.Id,
        String.concat
            "|"
            [ wireTag n
              ids (children n)
              ids (keyedChildren n)
              slotsOfRule n
              |> List.map (fun (k, r) -> k + ":" + ruleTags r)
              |> String.concat ";"
              slotsOfOwner n
              |> List.map (fun (k, o) -> k + ":" + ownerDesc o)
              |> String.concat ";"
              projection
              placed
              flag laws ]

    let defaultsHost: Node<string> =
        { Id = "s"
          Kind =
            NodeKind.Section
                { Title = "t"
                  Children = []
                  Owner = Some defaultOwner
                  Estimate = None }
          Annotation = None }

    let noteHost: Node<string> =
        { Id = "d"
          Kind = NodeKind.Note defaultNoteSpec
          Annotation = None }

    (Tree.preorderKeyed nodeWitness keyedWitness root |> List.map nodeLine)
    @ [ "allWireTags", String.concat "," allWireTags
        "kindCategories", mapDesc kindCategories
        "kindFieldNames", mapDesc kindFieldNames
        "opFieldNames", mapDesc opFieldNames
        "envelopeFieldNames", envelopeFieldNames |> Set.toList |> String.concat ","
        "defaultNoteSpec", enc noteHost
        "defaultOwner", enc defaultsHost
        "idsUnique", flag (keyedWitness.IdsUnique root) ]
    |> Map.ofList

/// The same questions asked of the generated TypeScript, over the F# tree's wire.
let private tsHarness (wire: string) =
    """const __r = decodeNode(__WIRE__);
if (!__r.ok) throw new Error('the F# wire did not decode: ' + JSON.stringify(__r.error));
const __root = __r.value;
const __out = (k, v) => console.log(k + '\u0001' + v);
const __ruleTags = (r) => Rule$.fold((acc, x) => { acc.push(x.$type); return acc; }, [], r).join(',');
const __owner = (o) => (o.name === undefined ? '-' : o.name) + '/' + o.priority;
const __ids = (ns) => ns.map((n) => n.id).join(',');
const __map = (m) => [...m].map(([k, s]) => k + '=' + [...s].join(',')).join(';');
const __all = [];
const __walk = (n) => { __all.push(n); for (const c of [...children(n), ...keyedChildren(n)]) __walk(c); };
__walk(__root);
for (const n of __all) {
  const k = n.kind;
  let proj = '';
  if (k.$type === 'Task') { const o = Trigger$.owner(k.trigger); proj = o === undefined ? '-' : __owner(o); }
  else if (k.$type === 'Section') proj = k.estimate === undefined ? '-' : String(Measure$.amount(k.estimate));
  const placedNode = keyedWitness.placeKeyedChild(n, n.id);
  const placed = placedNode === undefined ? 'none' : String(keyedWitness.idsUnique(placedNode));
  const laws = encodeNode(withChildren(children(n), n)) === encodeNode(n)
    && encodeNode(withKeyedChildren(keyedChildren(n), n)) === encodeNode(n);
  __out('node ' + n.id, [wireTag(n), __ids(children(n)), __ids(keyedChildren(n)),
    slotsOfRule(n).map(([f, r]) => f + ':' + __ruleTags(r)).join(';'),
    slotsOfOwner(n).map(([f, o]) => f + ':' + __owner(o)).join(';'),
    proj, placed, String(laws)].join('|'));
}
__out('allWireTags', allWireTags.join(','));
__out('kindCategories', __map(kindCategories));
__out('kindFieldNames', __map(kindFieldNames));
__out('opFieldNames', __map(opFieldNames));
__out('envelopeFieldNames', [...envelopeFieldNames].join(','));
__out('defaultNoteSpec', encodeNode({ id: 'd', kind: defaultNoteSpec }));
__out('defaultOwner', encodeNode({ id: 's', kind: { $type: 'Section', title: 't', children: [], owner: defaultOwner } }));
__out('idsUnique', String(keyedWitness.idsUnique(__root)));
"""
        .Replace("__WIRE__", System.Text.Json.JsonSerializer.Serialize wire)

[<Tests>]
let typescriptTests =
    testList
        "Revision 380 - structural derivations in the TypeScript host"
        [ testCase "requesting nothing emits typescriptModule byte for byte, on every vocabulary here" (fun _ ->
              for name, _, idl in vocabularies () do
                  Expect.equal (tsDerive [] idl) (Gen.typescriptModule (checkedOf idl) (tags idl)) name)

          testCase "a derived member is appended, never interleaved: the plain module is a prefix" (fun _ ->
              let cases =
                  [ for name, _, idl in vocabularies () -> name, [ Derivation.SpecDecoders ], idl ]
                  @ [ "derive (every request)", DeriveIdl.derivations, DeriveIdl.deriveIdl ]

              for name, ds, idl in cases do
                  match Gen.typescriptModule (checkedOf idl) (tags idl), tsDerive ds idl with
                  | Ok plain, Ok derived ->
                      // Below the stamp (Revision 505): the emission hash moves with the appended members.
                      let plain, derived = Snapshots.unstamped plain, Snapshots.unstamped derived
                      Expect.isTrue (derived.StartsWith(plain + "\n\n", System.StringComparison.Ordinal)) name
                      Expect.isTrue (derived.Length > plain.Length) (name + ": something was appended")
                  | p, d -> failtestf "%s: plain %A, derived %A" name (Result.isOk p) d)

          testCase "a request is admitted, or refused with the same typed error, exactly as on the F# path" (fun _ ->
              let common =
                  [ Derivation.StructuralAccess
                    Derivation.KeyedPositions
                    Derivation.VocabularyConstants ]

              let cases =
                  [ "fold, not recursive", [ Derivation.Fold "Measure" ], DeriveIdl.deriveIdl
                    "fold, undeclared", [ Derivation.Fold "Nothing" ], DeriveIdl.deriveIdl
                    "projection, no carrier", [ Derivation.Projections("Trigger", [ "colour" ]) ], DeriveIdl.deriveIdl
                    "projection, types differ", [ Derivation.Projections("Trigger", [ "fire" ]) ], DeriveIdl.deriveIdl
                    "fold beside a projection named fold",
                    [ Derivation.Fold "Rule"; Derivation.Projections("Rule", [ "fold" ]) ],
                    DeriveIdl.deriveIdl
                    "slots, undeclared", [ Derivation.SlotsOf "Nothing" ], DeriveIdl.deriveIdl
                    "slots, unheld", [ Derivation.SlotsOf "Guard" ], DeriveIdl.deriveIdl
                    "message map, no parameter", [ Derivation.MapMsg ], ScoreDomainIdl.scoreIdl
                    "message map, contravariant", [ Derivation.MapMsg ], contravariantIdl
                    "every request", DeriveIdl.derivations, DeriveIdl.deriveIdl
                    "score",
                    common @ [ Derivation.SlotsOf "Duration"; Derivation.DefaultRecords ],
                    ScoreDomainIdl.scoreIdl
                    "document", common, SecondDomainIdl.docIdl ]

              let refusals =
                  [ for name, ds, idl in cases do
                        match derive ds idl, tsDerive ds idl with
                        | Ok _, Ok _ -> ()
                        | Error f, Error t ->
                            Expect.equal t f (name + ": the same typed refusal")
                            yield name
                        | f, t -> failtestf "%s: F# %A, TypeScript %A" name (Result.isOk f) t ]

              Expect.isGreaterThanOrEqual refusals.Length 8 "the refusal cases refuse")

          testCase "the generated TypeScript agrees with the generated F#, under node, as data" (fun _ ->
              let root = agreementTree ()
              let expected = fsharpReport root

              let tsModule =
                  match tsDerive DeriveIdl.derivations DeriveIdl.deriveIdl with
                  | Ok s -> s
                  | Error e -> failtestf "TypeScript codegen refused the derivations vocabulary: %A" e

              match runTsModule tsModule (tsHarness (enc root)) with
              | None -> skiptest "node not on PATH — the executed TypeScript agreement is skipped"
              | Some lines ->
                  let actual = lineMap lines

                  Expect.isGreaterThanOrEqual
                      (expected |> Map.filter (fun k _ -> k.StartsWith "node ") |> Map.count)
                      11
                      "the tree reaches every node position"

                  for KeyValue(k, v) in expected do
                      match actual.TryFind k with
                      | Some a -> Expect.equal a v (sprintf "TypeScript and F# disagree on '%s'" k)
                      | None -> failtestf "the TypeScript run said nothing about '%s'" k

                  Expect.equal actual.Count expected.Count "no extra answers")

          testCase "the message map has no TypeScript counterpart, and emits nothing" (fun _ ->
              match tsDerive [] DeriveIdl.deriveIdl, tsDerive [ Derivation.MapMsg ] DeriveIdl.deriveIdl with
              | Ok plain, Ok mapped -> Expect.equal mapped plain "an admitted MapMsg adds no member"
              | p, m -> failtestf "plain %A, mapped %A" p m) ]

// ---------------------------------------------------------------------------
// Revision 381 — the declaration file types the derived members. The derived module and its derived
// declarations are held to EXACTLY the same names, mechanically, over every request each test
// vocabulary admits; with a TypeScript compiler (`FUARAN_CORE_TSC`), the declarations also compile
// and a typed consumer of every derived member checks against them.
// ---------------------------------------------------------------------------

let private tsDeclare (ds: Derivation list) (idl: Idl) =
    Gen.typescriptDeclarationsDerived ds (checkedOf idl) (tags idl)

/// Every name the module's `export { … }` statements name, as a consumer imports it (`U$ as U`
/// is `U`), in order.
let private exportedNames (moduleText: string) : string list =
    moduleText.Split('\n')
    |> Array.filter (fun l -> l.StartsWith("export { ", System.StringComparison.Ordinal))
    |> Array.collect (fun l ->
        l.Substring(9, l.Length - 9 - 3).Split(", ")
        |> Array.map (fun n ->
            match n.IndexOf " as " with
            | -1 -> n
            | i -> n.Substring(i + 4)))
    |> List.ofArray

/// Every VALUE name the declaration file declares (`export declare function|const <name>`), in
/// order. Types are not values: a module exports no type, so a type declares no export.
let private declaredNames (declarations: string) : string list =
    let m =
        System.Text.RegularExpressions.Regex.Matches(
            declarations,
            @"^export declare (?:function|const) ([A-Za-z_$][A-Za-z0-9_$]*)",
            System.Text.RegularExpressions.RegexOptions.Multiline
        )

    [ for x in m -> x.Groups[1].Value ]

/// Every request a vocabulary could be asked for: each general request, a `SlotsOf` per declared
/// type, a `Fold` and a projection of every field per union, singly — the admitted ones are what
/// the agreement test covers, and refusal parity covers the rest.
let private candidateRequests (idl: Idl) : Derivation list list =
    let general =
        [ Derivation.StructuralAccess
          Derivation.KeyedPositions
          Derivation.MapMsg
          Derivation.DefaultRecords
          Derivation.VocabularyConstants
          Derivation.SpecDecoders ]

    let typeNames =
        (idl.Enums |> List.map _.Name)
        @ (idl.Records |> List.map _.Name)
        @ (idl.Unions |> List.map _.Name)

    let perUnion =
        idl.Unions
        |> List.collect (fun u ->
            [ yield Derivation.Fold u.Name
              for f in u.Cases |> List.collect _.Fields |> List.map _.Name |> List.distinct do
                  yield Derivation.Projections(u.Name, [ f ]) ])

    (general @ (typeNames |> List.map Derivation.SlotsOf) @ perUnion
     |> List.map List.singleton)
    @ [ general ]

/// The vocabularies the agreement runs over here: every one this file generates, 374's derivations
/// vocabulary among them. 377's spec-decoder vocabulary is held by `IdlSpecDecoderTests`, which
/// compiles after it, through the same two functions below.
let private declarationVocabularies () : (string * Idl) list =
    [ for name, _, idl in vocabularies () -> name, idl ]

/// Revision 381 — hold one vocabulary's derived module and derived declarations to EXACTLY the same
/// names over every candidate request: an admitted request declares every name the module exports
/// and exports every name it declares, none twice; a refused one is refused by both with the same
/// typed error. Answers how many requests were admitted.
let declarationsAgreeOver (vocab: string) (idl: Idl) : int =
    let mutable admitted = 0

    for ds in candidateRequests idl do
        let label = sprintf "%s %A" vocab ds

        match tsDerive ds idl, tsDeclare ds idl with
        | Ok m, Ok d ->
            admitted <- admitted + 1
            let exported = exportedNames m
            let declared = declaredNames d

            Expect.equal (List.distinct declared) declared (label + ": no name is declared twice")

            Expect.equal
                (Set.ofList declared)
                (Set.ofList exported)
                (label + ": every exported name is declared, every declared name exported")
        | Error me, Error de -> Expect.equal de me (label + ": the same typed refusal")
        | m, d -> failtestf "%s: module %A, declarations %A" label (Result.isOk m) d

    admitted

/// The TypeScript compiler `FUARAN_CORE_TSC` names (`tsc.js`), as Revision 348's leg reads it.
let tscJs () : string option =
    match System.Environment.GetEnvironmentVariable "FUARAN_CORE_TSC" with
    | null
    | "" -> None
    | p when File.Exists p -> Some p
    | p -> failtestf "FUARAN_CORE_TSC names %s, which does not exist" p

/// `tsc --noEmit --strict` over `consumer.mts` beside `generated.mjs` / `generated.d.mts`, in a
/// fresh directory: the exit code and the compiler's output, or `None` without node.
let tscCheck (tsc: string) (files: (string * string) list) : (int * string) option =
    let dir =
        Path.Combine(Path.GetTempPath(), sprintf "fuaran-381-%s" (System.Guid.NewGuid().ToString "N"))

    Directory.CreateDirectory dir |> ignore

    try
        for name, text in files do
            File.WriteAllText(Path.Combine(dir, name), text)

        ChildProcess.command
            "node"
            (sprintf
                "\"%s\" --noEmit --strict --target es2022 --module nodenext --moduleResolution nodenext consumer.mts"
                tsc)
        |> ChildProcess.inDir dir
        |> ChildProcess.run
        |> Result.toOption
        |> Option.map (fun p -> p.Exit, p.Stdout + p.Stderr)
    finally
        try
            Directory.Delete(dir, true)
        with _ ->
            ()

/// Revision 381 — under `tsc`, the derived module and declarations of one vocabulary, every request
/// it admits at once, beside a consumer importing the whole module: the declarations compile.
let derivedDeclarationsCompile (tsc: string) (vocab: string) (idl: Idl) : unit =
    let admitted =
        candidateRequests idl
        |> List.concat
        |> List.distinct
        |> List.filter (fun d -> Result.isOk (tsDerive [ d ] idl))

    match tsDerive admitted idl, tsDeclare admitted idl with
    | Ok m, Ok d ->
        let consumer =
            "import * as G from './generated.mjs';\nconsole.log(Object.keys(G));\n"

        match tscCheck tsc [ "generated.mjs", m; "generated.d.mts", d; "consumer.mts", consumer ] with
        | None -> skiptest "node not on PATH"
        | Some(code, out) -> Expect.equal code 0 (sprintf "%s: tsc accepts the declarations: %s" vocab out)
    | m, d -> failtestf "%s: module %A, declarations %A" vocab (Result.isOk m) d

/// A consumer of every derived member of the derivations vocabulary, typed: each binding states
/// the type the declaration must give, and each `@ts-expect-error` line must NOT compile.
let private typedConsumer =
    String.concat
        "\n"
        [ "import { decodeNode, wireTag, allWireTags, children, withChildren, nodeWitness, keyedChildren, withKeyedChildren, keyedWitness, slotsOfRule, slotsOfOwner, Rule, Trigger, Measure, defaultNoteSpec, defaultOwner, kindCategories, kindFieldNames, envelopeFieldNames, opFieldNames, decodeNoteSpec, decodeNoteSpecAll, decodeNodeJson, decodeNodeJsonAll, decodeNodeAll, type Node, type NoteSpec, type Owner, type DecodeRefusal } from './generated.mjs';"
          "const r = decodeNode('{}');"
          "if (r.ok) {"
          "  const n: Node = r.value;"
          "  const tag: 'Section' | 'Choice' | 'Task' | 'Attempt' | 'Note' = wireTag(n);"
          "  const tags: ReadonlyArray<string> = allWireTags;"
          "  const kids: Node[] = children(n);"
          "  const same: Node = withChildren(kids, n);"
          "  const viaWitness: Node[] = nodeWitness.children(nodeWitness.replaceChildren(n, kids));"
          "  const id: string = nodeWitness.id(n);"
          "  const keyed: Node[] = keyedChildren(withKeyedChildren(keyedChildren(n), n));"
          "  const placed: Node | undefined = keyedWitness.placeKeyedChild(n, 'x');"
          "  const unique: boolean = keyedWitness.idsUnique(n);"
          "  const surface: string = keyedWitness.surface;"
          "  const rules: Array<[string, Rule]> = slotsOfRule(n);"
          "  const owners: Array<[string, Owner]> = slotsOfOwner(n);"
          "  const depth: number = rules.length === 0 ? 0 : Rule.fold((s: number, _v: Rule) => s + 1, 0, rules[0][1]);"
          "  const owner: Owner | undefined = n.kind.$type === 'Task' ? Trigger.owner(n.kind.trigger) : undefined;"
          "  const hours: number = n.kind.$type === 'Section' && n.kind.estimate !== undefined ? Measure.amount(n.kind.estimate) : 0;"
          "  // @ts-expect-error - a projection some case does not carry may be undefined"
          "  const ownerAlways: Owner = n.kind.$type === 'Task' ? Trigger.owner(n.kind.trigger) : defaultOwner;"
          "  // @ts-expect-error - children are nodes, not strings"
          "  const wrong: string[] = children(n);"
          "  console.log(tag, tags, same, viaWitness, id, keyed, placed, unique, surface, owners, depth, owner, hours, ownerAlways, wrong);"
          "}"
          "const note: NoteSpec = defaultNoteSpec;"
          "const owner0: Owner = defaultOwner;"
          "const cats: ReadonlyMap<string, ReadonlySet<string>> = kindCategories;"
          "const fields: ReadonlySet<string> | undefined = kindFieldNames.get('Note');"
          "const env: ReadonlySet<string> = envelopeFieldNames;"
          "const ops: ReadonlyMap<string, ReadonlySet<string>> = opFieldNames;"
          "const one = decodeNoteSpec({});"
          "const every = decodeNoteSpecAll({});"
          "if (!one.ok) { const e: DecodeRefusal = one.error; console.log(e.code); }"
          "if (!every.ok) { const es: DecodeRefusal[] = every.errors; console.log(es.length); }"
          "else { const v: NoteSpec = every.value; console.log(v.text); }"
          "const j = decodeNodeJson(JSON.parse('{}'));"
          "const ja = decodeNodeJsonAll(JSON.parse('{}'));"
          "const t = decodeNodeAll('{}');"
          "if (!t.ok) { const es: DecodeRefusal[] = t.errors; console.log(es); }"
          "// @ts-expect-error - a collecting decoder answers every defect, never one"
          "if (!ja.ok) { const e: DecodeRefusal = ja.errors; console.log(e); }"
          "console.log(note, owner0, cats, fields, env, ops, j);"
          "" ]

[<Tests>]
let declarationTests =
    testList
        "Revision 381 - the TypeScript declarations type the derived members"
        [ testCase "requesting nothing emits typescriptDeclarations byte for byte, on every vocabulary here" (fun _ ->
              for name, idl in declarationVocabularies () do
                  Expect.equal (tsDeclare [] idl) (Gen.typescriptDeclarations (checkedOf idl) (tags idl)) name)

          testCase
              "the derived module and its declarations name exactly the same members, for every admitted request"
              (fun _ ->
                  let admitted =
                      declarationVocabularies ()
                      |> List.sumBy (fun (vocab, idl) -> declarationsAgreeOver vocab idl)

                  Expect.isGreaterThanOrEqual admitted 60 "the agreement covers the admitted requests")

          testCase "the derivations vocabulary with every request agrees, and declares a member of every kind" (fun _ ->
              match
                  tsDerive DeriveIdl.derivations DeriveIdl.deriveIdl,
                  tsDeclare DeriveIdl.derivations DeriveIdl.deriveIdl
              with
              | Ok m, Ok d ->
                  Expect.equal (Set.ofList (declaredNames d)) (Set.ofList (exportedNames m)) "the same names"

                  for name in
                      [ "wireTag"
                        "allWireTags"
                        "children"
                        "withChildren"
                        "nodeWitness"
                        "keyedChildren"
                        "withKeyedChildren"
                        "keyedWitness"
                        "slotsOfRule"
                        "slotsOfOwner"
                        "Rule"
                        "Trigger"
                        "Measure"
                        "defaultNoteSpec"
                        "defaultOwner"
                        "kindCategories"
                        "kindFieldNames"
                        "envelopeFieldNames"
                        "opFieldNames"
                        "decodeNoteSpec"
                        "decodeNoteSpecAll"
                        "decodeNodeJson"
                        "decodeNodeJsonAll"
                        "decodeNodeAll" ] do
                      Expect.contains (declaredNames d) name (name + " is declared")

                  Expect.stringContains
                      d
                      "export declare function decodeNodeAll(s: string): { ok: true; value: Node } | { ok: false; errors: Array<DecodeRefusal> };"
                      "a collecting decoder answers DecodeRefusal[]"

                  Expect.stringContains
                      d
                      "  owner(v: Trigger): Owner | undefined;"
                      "a projection some case lacks is undefined there"

                  Expect.stringContains d "  amount(v: Measure): number;" "a projection every case carries is total"
              | m, d -> failtestf "module %A, declarations %A" m d)

          testCase "the declarations are the plain declarations plus a header note and appended members" (fun _ ->
              match
                  Gen.typescriptDeclarations (checkedOf DeriveIdl.deriveIdl) (tags DeriveIdl.deriveIdl),
                  tsDeclare DeriveIdl.derivations DeriveIdl.deriveIdl
              with
              | Ok plain, Ok derived ->
                  // Below the stamp (Revision 505): the emission hash moves with the appended members.
                  let plain = Snapshots.unstamped plain

                  let unheaded =
                      (Snapshots.unstamped derived).Split('\n')
                      |> Array.filter (fun l ->
                          not (
                              l.StartsWith("// Revision 381", System.StringComparison.Ordinal)
                              || l.StartsWith("// `mapMsg`", System.StringComparison.Ordinal)
                          ))
                      |> String.concat "\n"

                  Expect.isTrue
                      (unheaded.StartsWith(plain.TrimEnd('\n') + "\n\n", System.StringComparison.Ordinal))
                      "the plain declarations are a prefix once the header note is set aside"
              | p, d -> failtestf "plain %A, derived %A" p d)

          testCase "the message map is not declared, and the header comment says why" (fun _ ->
              match tsDeclare [ Derivation.MapMsg ] DeriveIdl.deriveIdl with
              | Ok d ->
                  Expect.isFalse (declaredNames d |> List.contains "mapMsg") "mapMsg is not declared"
                  let header = d.Substring(0, d.IndexOf "\n\n")
                  Expect.stringContains header "`mapMsg` is not declared" "the header states it"
                  Expect.stringContains header "carries no message type" "and why"
              | Error e -> failtestf "refused: %A" e)

          testCase "with a TypeScript compiler, every vocabulary's derived declarations compile" (fun _ ->
              match tscJs () with
              | None -> skiptest "FUARAN_CORE_TSC names no TypeScript compiler — the type-check leg cannot run"
              | Some tsc ->
                  for vocab, idl in declarationVocabularies () do
                      derivedDeclarationsCompile tsc vocab idl)

          testCase
              "with a TypeScript compiler, a typed consumer of every derived member checks, and a mistyped one does not"
              (fun _ ->
                  match tscJs () with
                  | None -> skiptest "FUARAN_CORE_TSC names no TypeScript compiler — the type-check leg cannot run"
                  | Some tsc ->
                      match
                          tsDerive DeriveIdl.derivations DeriveIdl.deriveIdl,
                          tsDeclare DeriveIdl.derivations DeriveIdl.deriveIdl
                      with
                      | Ok m, Ok d ->
                          let run (decls: string) =
                              tscCheck
                                  tsc
                                  [ "generated.mjs", m; "generated.d.mts", decls; "consumer.mts", typedConsumer ]

                          match run d with
                          | None -> skiptest "node not on PATH"
                          | Some(code, out) ->
                              Expect.equal code 0 (sprintf "tsc accepts the typed consumer: %s" out)

                              // The falsifier: the plain declarations (Revision 380's state) fail the same consumer.
                              match
                                  Gen.typescriptDeclarations (checkedOf DeriveIdl.deriveIdl) (tags DeriveIdl.deriveIdl)
                              with
                              | Ok plain ->
                                  match run plain with
                                  | Some(code, _) ->
                                      Expect.notEqual code 0 "the undeclared members fail the same consumer"
                                  | None -> ()
                              | Error e -> failtestf "plain refused: %A" e
                      | m, d -> failtestf "module %A, declarations %A" (Result.isOk m) d) ]

// ---------------------------------------------------------------------------
// Revision 403 — a PROJECTED kind under the derivations. A kind projection (Revision 945) replaces a
// kind's record, encoder and decoder with host source, so the generator can neither construct
// the record (the message map) nor read its field shapes (the witness, the keyed walk, the slot
// enumerators) from the kind's wire fields — the two differ exactly where a projection earns its
// keep. The vocabulary below projects `Gate`, whose wire `rule` is OPTIONAL (absent meaning
// `Always`) while the record's `Rule` is REQUIRED: the optionality the SlotsOf defect was
// recorded with. The projection supplies its map (`MapMsg`) and declares its record's fields
// (`RecordFields`); without them each emission that needs them refuses by name. The compiled
// leg runs the emission under `dotnet fsi` — and runs the pre-403 reading (the wire fields read
// as the record's) through the same probe, which must FAIL to compile, so the probe can tell
// the fixed emission from the defect.
// ---------------------------------------------------------------------------

module internal Projected =
    let field name ty opt =
        { Name = name
          Type = ty
          Opt = opt
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = Annotations.Empty }

    let req name ty = field name ty Required
    let opt name ty = field name ty Optional

    let case tag fields =
        { Tag = tag
          Fields = fields
          Annotations = Annotations.Empty
          Hosted = None }

    let rule = TUnion("Rule", [])
    let trigger = TUnion("Trigger", [])

    /// The gate's wire fields: a structural child, a case table of keyed nodes, an OPTIONAL rule
    /// and a message-carrying trigger.
    let gateWire =
        [ req "body" TNode
          req "steps" (TList(TRecord("Step", [])))
          opt "rule" rule
          req "trigger" trigger ]

    let idlWith (gateFields: IdlField list) : Idl =
        { Enums = []
          Unions =
            [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                Name = "Rule"
                Params = []
                Cases = [ case "Always" []; case "Equals" [ req "key" TStr; req "value" TStr ] ]
                Annotations = Annotations.Empty
                Discrimination = UnionDiscrimination.Tagged }
              { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                Name = "Trigger"
                Params = []
                Cases =
                  [ case
                        "Timer"
                        [ req "every" TInt
                          req
                              "fire"
                              (TFn
                                  { FSharp = "int -> 'Msg"
                                    TypeScript = "(x: int) => Msg"
                                    Placeholder = "(fun (_: int) -> box \"<closure>\")" }) ]
                    case "Manual" [ req "label" TStr ] ]
                Annotations = Annotations.Empty
                Discrimination = UnionDiscrimination.Tagged } ]
          Records =
            [ { Name = "Step"
                Params = []
                Fields = [ req "label" TStr; req "body" TNode ]
                Annotations = Annotations.Empty
                Inline = false } ]
          Kinds =
            [ { Tag = "Gate"
                Category = "flow"
                Fields = gateFields
                Annotations = Annotations.Empty }
              { Tag = "Leaf"
                Category = "flow"
                Fields = [ req "text" TStr ]
                Annotations = Annotations.Empty } ]
          Defaults = []
          NodeFields = []
          Ops = []
          Wire = WireShape.Default
          Harden = HardenPolicy.Undeclared
          Contracts = [] }

    let idl = idlWith gateWire

    /// The record's fields at their host shapes: `rule` REQUIRED where the wire's is optional.
    let recordFields =
        [ req "body" TNode
          req "steps" (TList(TRecord("Step", [])))
          req "rule" rule
          req "trigger" trigger ]

    /// The map, written once in host source beside the record — as `Mk` is.
    let gateMap =
        "and private mapMsgGateSpec<'Msg, 'Msg2> (f: 'Msg -> 'Msg2) (v: GateSpec<'Msg>) : GateSpec<'Msg2> =\n"
        + "    ({ Body = mapMsg f v.Body; Steps = List.map (mapMsgStep f) v.Steps; Rule = v.Rule; Trigger = mapMsgTrigger f v.Trigger }: GateSpec<'Msg2>)"

    let projection (map: string option) (fields: IdlField list option) : KindProjection =
        { SpecDecl =
            "GateSpec<'Msg> =\n    { Body: Node<'Msg>\n      Steps: Step<'Msg> list\n      Rule: Rule\n      Trigger: Trigger<'Msg> }"
          Encoder =
            "and private encGateSpec<'Msg> (s: GateSpec<'Msg>) : JVal =\n"
            + "    Canonical.typed \"Gate\" ([ Some(\"body\", encNode s.Body); Some(\"steps\", JArr(List.map encStep s.Steps)); (match s.Rule with Rule.Always -> None | r -> Some(\"rule\", encRule r)); Some(\"trigger\", encTrigger s.Trigger) ] |> List.choose id)"
          Decoder =
            "and private decGateSpec (j: JVal) : Result<GateSpec<obj>, DecodeError> =\n"
            + "    dObj j |> Result.bind (fun __fs ->\n"
            + "    dReq \"body\" __fs decNode |> Result.bind (fun body ->\n"
            + "    dReq \"steps\" __fs (dList decStep) |> Result.bind (fun steps ->\n"
            + "    dOpt \"rule\" __fs decRule |> Result.bind (fun rule ->\n"
            + "    dReq \"trigger\" __fs decTrigger |> Result.bind (fun trigger ->\n"
            + "    Ok { Body = body; Steps = steps; Rule = Option.defaultValue Rule.Always rule; Trigger = trigger })))))"
          Mk = None
          MapMsg = map
          RecordFields = fields }

    let supportWith (map: string option) (fields: IdlField list option) : GenSupport =
        { GenSupport.Empty with
            KindProjections = Map.ofList [ "Gate", projection map fields ] }

    /// The projection as a host supplies it in full.
    let support = supportWith (Some gateMap) (Some recordFields)

    let tags = [ "Gate"; "Leaf" ]

    let derive (sup: GenSupport) (ds: Derivation list) (idl: Idl) =
        Gen.fsharpModuleDerived sup ds "Projected" (checkedOf idl) tags

    let refusal (r: Result<string, CodegenError>) : string * string =
        match r with
        | Error(CodegenError.UnsupportedConstruct(construct, principle, _)) -> construct, principle
        | Error e -> failtestf "expected UnsupportedConstruct, got %A" e
        | Ok _ -> failtest "expected a refusal, got a module"

    let emitted (r: Result<string, CodegenError>) : string =
        match r with
        | Ok s -> s
        | Error e -> failtestf "codegen refused: %s" (CodegenError.describe e)

    /// Run a script under `dotnet fsi` with compiler `flags`: its exit code and both streams, or
    /// None without `dotnet`.
    let runFsiWith (flags: string) (source: string) : (int * string * string) option =
        let path =
            Path.Combine(Path.GetTempPath(), sprintf "fuaran-403-%s.fsx" (System.Guid.NewGuid().ToString("N")))

        File.WriteAllText(path, source)

        try
            ChildProcess.run (ChildProcess.command "dotnet" ("fsi " + flags + "\"" + path + "\""))
            |> Result.toOption
            |> Option.map (fun p -> p.Exit, p.Stdout, p.Stderr)
        finally
            try
                File.Delete path
            with _ ->
                ()

    let runFsi = runFsiWith ""

    let dllRef (name: string) =
        "#r @\"" + Path.Combine(System.AppContext.BaseDirectory, name) + "\"\n"

    /// A script compiling the emitted module `name` ahead of `body`.
    let scriptOf (name: string) (moduleText: string) (body: string) =
        dllRef "Fuaran.Core.Text.dll"
        + dllRef "Fuaran.Core.Wire.dll"
        + dllRef "Fuaran.Core.Tree.dll"
        + dllRef "Fuaran.Core.Validator.dll"
        + moduleText.Replace("module " + name + "\n", "")
        + "\n\n"
        + body

    let script = scriptOf "Projected"

    let derivations =
        [ Derivation.StructuralAccess
          Derivation.KeyedPositions
          Derivation.SlotsOf "Rule"
          Derivation.MapMsg ]

    /// What the compiled module is asked: the walks, the rule slot, and the mapped handler.
    let probe =
        String.concat
            "\n"
            [ "let gate: Node<string> ="
              "    { Id = \"g\""
              "      Kind ="
              "        NodeKind.Gate"
              "            { Body = { Id = \"body\"; Kind = NodeKind.Leaf { Text = \"b\" } }"
              "              Steps = [ { Label = \"one\"; Body = { Id = \"step\"; Kind = NodeKind.Leaf { Text = \"s\" } } } ]"
              "              Rule = Rule.Equals(\"k\", \"v\")"
              "              Trigger = Trigger.Timer(5, fun i -> sprintf \"tick %d\" i) } }"
              "printfn \"children\\t%s\" (children gate |> List.map _.Id |> String.concat \",\")"
              "printfn \"keyed\\t%s\" (keyedChildren gate |> List.map _.Id |> String.concat \",\")"
              "printfn \"slots\\t%s\" (slotsOfRule gate |> List.map (fun (k, r) -> sprintf \"%s=%A\" k r) |> String.concat \",\")"
              "match (mapMsg (fun (s: string) -> s.Length) gate).Kind with"
              "| NodeKind.Gate g ->"
              "    match g.Trigger with"
              "    | Trigger.Timer(_, fire) -> printfn \"mapped\\t%d\" (fire 7)"
              "    | Trigger.Manual _ -> printfn \"mapped\\tmanual\""
              "| NodeKind.Leaf _ -> printfn \"mapped\\tleaf\""
              "printfn \"encoded\\t%s\" (encodeNode gate)" ]

[<Tests>]
let projectedKindTests =
    testList
        "Revision 403 - a projected kind under the derivations"
        [ testCase "with its map supplied, MapMsg over a projected kind composes it" (fun _ ->
              let src =
                  Projected.emitted (Projected.derive Projected.support [ Derivation.MapMsg ] Projected.idl)

              Expect.stringContains src Projected.gateMap "the projection's map, verbatim, in the message map's group"

              Expect.stringContains
                  src
                  "    | NodeKind.Gate s -> NodeKind.Gate(mapMsgGateSpec f s)"
                  "the kind arm calls it")

          testCase "with no map, MapMsg over a projected kind is refused, with the same message" (fun _ ->
              let construct, principle =
                  Projected.refusal (
                      Projected.derive
                          (Projected.supportWith None (Some Projected.recordFields))
                          [ Derivation.MapMsg ]
                          Projected.idl
                  )

              Expect.equal construct "the message map over the projected kind 'Gate'" "the construct, by name"

              Expect.equal
                  principle
                  "a projected kind's record is verbatim host source, so the generator cannot construct it"
                  "the principle, unchanged")

          testCase "the slot enumerator reads the RECORD's shape: a required member, not the wire's option" (fun _ ->
              let src =
                  Projected.emitted (Projected.derive Projected.support [ Derivation.SlotsOf "Rule" ] Projected.idl)

              Expect.stringContains
                  src
                  "        | NodeKind.Gate s -> [ \"rule\", s.Rule ]"
                  "the record's required Rule"

              Expect.isFalse (src.Contains "match s.Rule with Some") "not the wire's optional rule")

          testCase "with no declared record, each emission that reads one refuses by name" (fun _ ->
              let undeclared = Projected.supportWith (Some Projected.gateMap) None

              let without (names: string list) =
                  Projected.idlWith (Projected.gateWire |> List.filter (fun f -> not (List.contains f.Name names)))

              // A wire holding a node directly: even the plain module's witness cannot say which
              // member of the record holds it.
              Expect.equal
                  (fst (
                      Projected.refusal (
                          Gen.fsharpModuleWith undeclared "Projected" (checkedOf Projected.idl) Projected.tags
                      )
                  ))
                  "the node witness's children of the projected kind 'Gate'"
                  "the witness, in the plain module"

              Expect.equal
                  (fst (Projected.refusal (Projected.derive undeclared [ Derivation.StructuralAccess ] Projected.idl)))
                  "the structural children of the projected kind 'Gate'"
                  "the public structural access"

              // Nodes only within a record: the witness has no child to read, the keyed walk does.
              let keyedOnly = without [ "body" ]

              Expect.isOk
                  (Gen.fsharpModuleWith undeclared "Projected" (checkedOf keyedOnly) Projected.tags)
                  "no direct node on the wire: the witness reads nothing of the record"

              Expect.equal
                  (fst (Projected.refusal (Projected.derive undeclared [ Derivation.KeyedPositions ] keyedOnly)))
                  "the keyed node positions of the projected kind 'Gate'"
                  "the keyed walk"

              // No node on the wire at all: the node walks admit it; the slot enumerator still
              // refuses, because a record may hold a value its wire spells otherwise.
              let nodeFree = without [ "body"; "steps" ]

              Expect.isOk
                  (Projected.derive undeclared [ Derivation.StructuralAccess; Derivation.KeyedPositions ] nodeFree)
                  "a node-free wire: no node position to read"

              Expect.equal
                  (fst (Projected.refusal (Projected.derive undeclared [ Derivation.SlotsOf "Rule" ] nodeFree)))
                  "a slot enumerator over 'Rule' through the projected kind 'Gate'"
                  "the slot enumerator, always")

          testCase "a declared record field at a type the module does not declare is refused" (fun _ ->
              let sup =
                  Projected.supportWith
                      (Some Projected.gateMap)
                      (Some(Projected.recordFields @ [ Projected.req "owner" (TRecord("Owner", [])) ]))

              Expect.equal
                  (fst (
                      Projected.refusal (Gen.fsharpModuleWith sup "Projected" (checkedOf Projected.idl) Projected.tags)
                  ))
                  "the projected record field 'Gate.owner' at the undeclared type 'Owner'"
                  "the field and the type, by name")

          testCase
              "compiled: the walks, the slots and the map read the record; the wire's reading does not compile"
              (fun _ ->
                  let fixedSrc =
                      Projected.emitted (Projected.derive Projected.support Projected.derivations Projected.idl)

                  match Projected.runFsi (Projected.script fixedSrc Projected.probe) with
                  | None -> skiptest "dotnet not on PATH - the compiled projection check is skipped"
                  | Some(code, out, err) ->
                      Expect.equal code 0 (sprintf "the emission compiles and runs: %s" err)

                      let lines =
                          out.Replace("\r\n", "\n").Split('\n')
                          |> Array.filter (fun l -> l <> "")
                          |> List.ofArray

                      Expect.equal
                          lines
                          [ "children\tbody"
                            "keyed\tstep"
                            "slots\trule=Equals (\"k\", \"v\")"
                            "mapped\t6"
                            "encoded\t{\"id\":\"g\",\"kind\":{\"$type\":\"Gate\",\"body\":{\"id\":\"body\",\"kind\":{\"$type\":\"Leaf\",\"text\":\"b\"}},\"rule\":{\"$type\":\"Equals\",\"key\":\"k\",\"value\":\"v\"},\"steps\":[{\"body\":{\"id\":\"step\",\"kind\":{\"$type\":\"Leaf\",\"text\":\"s\"}},\"label\":\"one\"}],\"trigger\":{\"$type\":\"Timer\",\"every\":5,\"fire\":\"<closure>\"}}}" ]
                          "the record's members, walked, enumerated and mapped"

                      // The go-red: the pre-403 reading — the wire's fields taken as the record's —
                      // through the same probe. It emits, and it does not compile.
                      let wireReading =
                          Projected.emitted (
                              Projected.derive
                                  (Projected.supportWith (Some Projected.gateMap) (Some Projected.gateWire))
                                  Projected.derivations
                                  Projected.idl
                          )

                      match Projected.runFsi (Projected.script wireReading Projected.probe) with
                      | None -> skiptest "dotnet not on PATH"
                      | Some(code, _, err) ->
                          Expect.notEqual code 0 "the wire's optional rule against the record's required one"
                          Expect.stringContains err "FS0001" "a type mismatch, as recorded")

          testCase "the support document carries the map and the record fields, and reads them back" (fun _ ->
              let doc: SupportDocument =
                  { Support = Projected.support
                    HostPrelude = None }

              let text = SupportArtifact.render doc
              Expect.stringContains text "\"mapMsg\"" "the map is rendered"
              Expect.stringContains text "\"recordFields\"" "the record fields are rendered"

              match SupportArtifact.parse text with
              | Error e -> failtestf "support.json did not parse: %s" e
              | Ok back ->
                  Expect.equal back.Support Projected.support "every member round-trips"
                  Expect.equal (SupportArtifact.render back) text "and the bytes are stable"

              let bare =
                  SupportArtifact.render
                      { Support = Projected.supportWith None None
                        HostPrelude = None }

              Expect.isFalse (bare.Contains "mapMsg" || bare.Contains "recordFields") "neither key when undeclared")

          testCase "the diff sees a change to either member as a support change" (fun _ ->
              let snap (sup: GenSupport) =
                  match
                      Diff.parse
                          (Artifact.render Projected.idl)
                          (Some(SupportArtifact.render { Support = sup; HostPrelude = None }))
                  with
                  | Ok s -> s.Support
                  | Error e -> failtestf "snapshot: %s" e

              let full = snap Projected.support
              Expect.notEqual (snap (Projected.supportWith None (Some Projected.recordFields))) full "the map"
              Expect.notEqual (snap (Projected.supportWith (Some Projected.gateMap) None)) full "the record fields") ]

// ---------------------------------------------------------------------------
// Revision 511 — the laws of `Decl`, the ONE resolution every emitter reads. The emitters' bytes
// are held by the drift guards; these hold the resolution itself, over every certification
// vocabulary this suite carries, so a change to the walk that happens to leave today's fixtures
// unmoved is still caught by the property it breaks.
// ---------------------------------------------------------------------------

module private DeclLaws =
    open Fuaran.Core.Idl.Emit

    let field name ty opt =
        { Name = name
          Type = ty
          Opt = opt
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = Annotations.Empty }

    let case tag fields =
        { Tag = tag
          Fields = fields
          Annotations = Annotations.Empty
          Hosted = None }

    /// A vocabulary whose node ENVELOPE is the only root of a record and an enum — reached from
    /// no kind — so a resolution that forgot the envelope as a root would drop them.
    let enveloped: Idl =
        { MiniIdl.miniIdl with
            Enums = MiniIdl.miniIdl.Enums @ [ Declare.enumOf "Tone" [ "Quiet"; "Loud" ] ]
            Records =
                MiniIdl.miniIdl.Records
                @ [ { Name = "Style"
                      Params = []
                      Fields = [ field "tone" (TEnum "Tone") Required ]
                      Annotations = Annotations.Empty
                      Inline = false } ]
            NodeFields = [ field "style" (TRecord("Style", [])) Optional ] }

    /// Every vocabulary the suite carries ahead of this file, named.
    let vocabularies () : (string * Idl) list =
        let vectors, _, _ = DecodeVectorsIdl.current ()

        [ "mini", MiniIdl.miniIdl
          "derive", DeriveIdl.deriveIdl
          "reference", ReferenceIdl.refIdl
          "value-coverage", ReferenceIdl.valueCoverageIdl
          "unsorted-coverage", ReferenceIdl.unsortedCoverageIdl
          "score", ScoreDomainIdl.scoreIdl
          "second-domain", SecondDomainIdl.docIdl
          "doc-annotated", IdlDocAnnotationTests.docIdl
          "refusal-corners", RefusalCornersIdl.idl
          "decode-vectors", vectors
          "projected", Projected.idl
          "enveloped", enveloped ]

    let tagsOf (idl: Idl) = idl.Kinds |> List.map _.Tag

    let all (idl: Idl) = Decl.resolve idl Map.empty (tagsOf idl)

    /// The names a type mentions STRUCTURALLY (not through signature or hosted text).
    let rec named (t: IdlType) : string list =
        match t with
        | TEnum n
        | TRecord(n, _) -> [ n ]
        | TUnion(n, args) -> n :: List.collect named args
        | TList i
        | TMap i -> named i
        | THosted h -> h.Wire |> Option.map named |> Option.defaultValue []
        | _ -> []

    /// An independent reference walk — a breadth-first closure over names, scanning signature and
    /// hosted text for declared names as the reach rule states — so the resolution's reach is
    /// checked against a second spelling of the rule, not against itself.
    let referenceReach (idl: Idl) (kinds: IdlKind list) : Set<string> =
        let declaredNames =
            (idl.Enums |> List.map _.Name)
            @ (idl.Unions |> List.map _.Name)
            @ (idl.Records |> List.map _.Name)

        let textNames (text: string) =
            declaredNames |> List.filter (fun n -> text.Contains n)

        let rec mentions (t: IdlType) : string list =
            match t with
            | TFn sg -> textNames sg.FSharp
            | THosted h ->
                (h.Wire |> Option.map mentions |> Option.defaultValue [])
                @ textNames (h.FSharp + " " + h.Encode + " " + h.Decode)
            | TUnion(n, args) -> n :: List.collect mentions args
            | TList i
            | TMap i -> mentions i
            | TEnum n
            | TRecord(n, _) -> [ n ]
            | _ -> []

        let fieldsOfName (n: string) : IdlField list =
            match idl.Unions |> List.tryFind (fun u -> u.Name = n) with
            | Some u -> u.Cases |> List.collect _.Fields
            | None ->
                match idl.Records |> List.tryFind (fun r -> r.Name = n) with
                | Some r -> r.Fields
                | None -> []

        let roots =
            (kinds |> List.collect _.Fields) @ idl.NodeFields
            |> List.collect (fun f -> mentions f.Type)

        let rec close (seen: Set<string>) (frontier: string list) =
            match frontier with
            | [] -> seen
            | n :: rest when seen.Contains n -> close seen rest
            | n :: rest ->
                let next = fieldsOfName n |> List.collect (fun f -> mentions f.Type)
                close (seen.Add n) (rest @ next)

        close Set.empty roots

    let reachedNames (d: Decl) =
        Set.unionMany
            [ d.Enums |> List.map _.Name |> Set.ofList
              d.Unions |> List.map _.Name |> Set.ofList
              d.Records |> List.map _.Name |> Set.ofList ]

    /// A generic union whose recursion GROWS its argument: no finite instantiation set.
    let growing: Idl =
        { MiniIdl.miniIdl with
            Unions =
                [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                    Name = "Grow"
                    Params = [ "T" ]
                    Cases =
                      [ case "Leaf" [ field "value" (TVar "T") Required ]
                        case "Deeper" [ field "next" (TUnion("Grow", [ TList(TVar "T") ])) Required ] ]
                    Annotations = Annotations.Empty
                    Discrimination = UnionDiscrimination.Tagged } ]
            Kinds =
                [ { Tag = "Holder"
                    Category = "x"
                    Fields = [ field "g" (TUnion("Grow", [ TStr ])) Required ]
                    Annotations = Annotations.Empty } ]
            Records = []
            Enums = []
            NodeFields = [] }

    /// Every type application of a generic union inside `t`.
    let rec applications (t: IdlType) : IdlType list =
        match t with
        | TUnion(_, args) when not args.IsEmpty -> t :: List.collect applications args
        | TUnion(_, args) -> List.collect applications args
        | TList x
        | TMap x -> applications x
        | _ -> []

open Fuaran.Core.Idl.Emit

[<Tests>]
let declLaws =
    let each (name: string) (law: Idl -> unit) =
        testCase name (fun () ->
            for (vocabulary, idl) in DeclLaws.vocabularies () do
                try
                    law idl
                with ex ->
                    failtestf "[%s] %s" vocabulary ex.Message)

    testList
        "Revision 511 — the laws of the one resolution (Decl)"
        [ each "reach is exactly the reference walk's closure from the selected kinds and the envelope" (fun idl ->
              let d = DeclLaws.all idl
              Expect.equal (DeclLaws.reachedNames d) (DeclLaws.referenceReach idl d.Kinds) "reach")

          each "reach is closed: every declared name a reached declaration mentions is reached" (fun idl ->
              let d = DeclLaws.all idl
              let reached = DeclLaws.reachedNames d

              let declared =
                  Set.unionMany
                      [ idl.Enums |> List.map _.Name |> Set.ofList
                        idl.Unions |> List.map _.Name |> Set.ofList
                        idl.Records |> List.map _.Name |> Set.ofList ]

              let fieldLists =
                  (d.Kinds |> List.map _.Fields)
                  @ [ idl.NodeFields ]
                  @ (d.Unions |> List.collect (fun u -> u.Cases |> List.map _.Fields))
                  @ (d.Records |> List.map _.Fields)

              for fs in fieldLists do
                  for f in fs do
                      for n in DeclLaws.named f.Type do
                          if declared.Contains n then
                              Expect.isTrue (reached.Contains n) (sprintf "'%s' (field '%s') is reached" n f.Name))

          each "the reached declarations are in DECLARATION order, the kinds in the caller's order" (fun idl ->
              let d = DeclLaws.all idl
              let names = DeclLaws.reachedNames d
              Expect.equal d.Enums (idl.Enums |> List.filter (fun e -> names.Contains e.Name)) "enums"
              Expect.equal d.Unions (idl.Unions |> List.filter (fun u -> names.Contains u.Name)) "unions"
              Expect.equal d.Records (idl.Records |> List.filter (fun r -> names.Contains r.Name)) "records"
              let reversed = DeclLaws.tagsOf idl |> List.rev
              let r = Decl.resolve idl Map.empty (reversed @ [ "NoSuchKind" ])

              Expect.equal
                  (r.Kinds |> List.map _.Tag)
                  reversed
                  "kinds in the caller's order; an unknown tag selects nothing")

          each "reach is monotone in the selection: one kind reaches a subset of all of them" (fun idl ->
              let whole = DeclLaws.reachedNames (DeclLaws.all idl)

              for tag in DeclLaws.tagsOf idl do
                  let one = DeclLaws.reachedNames (Decl.resolve idl Map.empty [ tag ])
                  Expect.isTrue (Set.isSubset one whole) (sprintf "kind '%s'" tag))

          each "the whole-vocabulary resolution holds every declaration, in declaration order" (fun idl ->
              let d = Decl.declared idl
              Expect.equal d.Enums idl.Enums "enums"
              Expect.equal d.Unions idl.Unions "unions"
              Expect.equal d.Records idl.Records "records"
              Expect.equal d.Kinds idl.Kinds "kinds"
              Expect.isTrue d.Projections.IsEmpty "no host projections")

          each "the node holders are the least fixpoint over the reached declarations" (fun idl ->
              let d = DeclLaws.all idl
              let hs = d.NodeHolders
              Expect.isTrue (Set.isSubset hs (DeclLaws.reachedNames d)) "only reached declarations hold"

              for u in d.Unions do
                  let holds =
                      u.Cases
                      |> List.exists (fun c -> c.Fields |> List.exists (fun f -> Decl.holdsIn hs f.Type))

                  Expect.equal (hs.Contains u.Name) holds (sprintf "union '%s'" u.Name)

              for r in d.Records do
                  let holds = r.Fields |> List.exists (fun f -> Decl.holdsIn hs f.Type)
                  Expect.equal (hs.Contains r.Name) holds (sprintf "record '%s'" r.Name))

          each "the message parameter reaches the tree all at once: Node, NodeKind and a dispatching spec" (fun idl ->
              let d = DeclLaws.all idl
              let specs = idl.Kinds |> List.exists (fun k -> d.Msg.Contains(k.Tag + "Spec"))
              Expect.equal (d.Msg.Contains "Node") specs "Node"
              Expect.equal (d.Msg.Contains "NodeKind") specs "NodeKind")

          each "wire equality goes only to a non-generic declaration holding a host-only closure" (fun idl ->
              let d = DeclLaws.all idl

              let closure (f: IdlField) =
                  f.Opt = HostOnly
                  && (match f.Type with
                      | TFn s -> s.FSharp.Contains "->"
                      | _ -> false)

              for key in d.EqualityCapable do
                  let fields, generic =
                      if key = "Node" then
                          idl.NodeFields, d.Msg.Contains "Node"
                      elif key.StartsWith "R:" then
                          (idl.Records |> List.find (fun r -> r.Name = key.Substring 2)).Fields,
                          d.Msg.Contains(key.Substring 2)
                      else
                          (idl.Kinds |> List.find (fun k -> k.Tag = key.Substring 2)).Fields,
                          d.Msg.Contains(key.Substring 2 + "Spec")

                  Expect.isFalse generic (sprintf "'%s' is generic in the message" key)
                  Expect.isTrue (fields |> List.exists closure) (sprintf "'%s' holds a host-only closure" key))

          each "a host projection changes no reach and withdraws only its own kind from wire equality" (fun idl ->
              let plain = DeclLaws.all idl

              let projection: KindProjection =
                  { SpecDecl = ""
                    Encoder = ""
                    Decoder = ""
                    Mk = None
                    MapMsg = None
                    RecordFields = None }

              for k in idl.Kinds do
                  let projected =
                      Decl.resolve idl (Map.ofList [ k.Tag, projection ]) (DeclLaws.tagsOf idl)

                  Expect.equal (DeclLaws.reachedNames projected) (DeclLaws.reachedNames plain) "reach"
                  Expect.equal projected.NodeHolders plain.NodeHolders "node holders"
                  Expect.equal projected.Msg plain.Msg "msg"
                  Expect.isFalse (projected.EqualityCapable.Contains("S:" + k.Tag)) "the projected kind")

          each "the envelope layout is the declared shape: the kind under 'kind', or merged" (fun idl ->
              let d = DeclLaws.all idl
              Expect.equal d.Envelope.Members idl.NodeFields "the envelope members"

              match idl.Wire.NodeEnvelope, d.Envelope.Kind with
              | NodeEnvelopeShape.NestedKind, KindPlacement.NestedUnder "kind"
              | NodeEnvelopeShape.FlatKind, KindPlacement.Merged -> ()
              | shape, placement -> failtestf "%A placed as %A" shape placement)

          each
              "a case is bare exactly when it is the declared transparent case, printable bare only with one field"
              (fun idl ->
                  let d = DeclLaws.all idl

                  for u in d.Unions do
                      for c in u.Cases do
                          match Decl.caseLayout d u c, Decl.transparentTag d u with
                          | CaseLayout.Tagged, Some t -> Expect.notEqual t c.Tag (sprintf "%s.%s" u.Name c.Tag)
                          | CaseLayout.Tagged, None -> ()
                          | CaseLayout.Bare(Ok f), Some t ->
                              Expect.equal t c.Tag "the transparent tag"
                              Expect.equal [ f ] c.Fields "its one field"
                          | CaseLayout.Bare(Error _), Some t ->
                              Expect.equal t c.Tag "the transparent tag"
                              Expect.notEqual c.Fields.Length 1 "refused only off one field"
                          | layout, None -> failtestf "%s.%s laid out %A with no transparent case" u.Name c.Tag layout)

          each "the instantiations are closed, unique and ordered by instance name" (fun idl ->
              match Decl.instantiations idl with
              | Error e -> failtestf "refused: %s" (CodegenError.describe e)
              | Ok insts ->
                  let names = insts |> List.map _.Name
                  Expect.equal names (List.sort names) "ordered"
                  Expect.equal names (List.distinct names) "unique"

                  let generic (n: string) =
                      idl.Unions |> List.exists (fun u -> u.Name = n && not u.Params.IsEmpty)

                  for i in insts do
                      Expect.isNonEmpty i.Declaration.Params (sprintf "'%s' is of a generic union" i.Name)

                      for c in i.Declaration.Cases do
                          for f in c.Fields do
                              if f.Opt <> HostOnly then
                                  for a in DeclLaws.applications (TypeParams.substitute i.Subst f.Type) do
                                      match a with
                                      | TUnion(n, _) when generic n ->
                                          Expect.contains names (Decl.instName a) (sprintf "'%s' reaches it" i.Name)
                                      | _ -> ())

          testCase "a recursion that grows its type argument has no finite instantiation set, and says so" (fun () ->
              match Decl.instantiations DeclLaws.growing with
              | Error(CodegenError.UnsupportedConstruct(construct, _, _)) ->
                  Expect.equal
                      construct
                      "the generic union 'Grow', which has no finite set of instantiations: Grow<'T> reaches Grow<list<'T>>"
                      "the declaration, and what it reaches itself at"
              | other -> failtestf "expected the refusal, got %A" other)

          testCase "an instance name is a declaration's own name, with its arguments mangled after it" (fun () ->
              Expect.equal (Decl.instName (TUnion("Binding", []))) "Binding" "non-generic"
              Expect.equal (Decl.instName (TUnion("Binding", [ TFloat ]))) "Binding_float" "generic"

              Expect.equal
                  (Decl.instName (TUnion("Binding", [ TList(TRecord("SelectOption", [])) ])))
                  "Binding_list_SelectOption"
                  "nested")

          each "the resolution is a function of its inputs" (fun idl ->
              Expect.equal (DeclLaws.all idl) (DeclLaws.all idl) "two resolutions agree") ]

// ---------------------------------------------------------------------------
// Revision 511 (S12) — the TypeScript backend's derivation admission is the F# path's admission over
// a resolution with NO host projections: a projection is F# source, and the TypeScript host
// declares none. So a projection that makes the F# path refuse a derivation (a projected kind
// whose record declares no fields, under a wire that holds a node) leaves the TypeScript backend
// admitting it, by rule rather than by accident; and without the projection the two agree.
// ---------------------------------------------------------------------------

[<Tests>]
let typescriptAdmission =
    testList
        "Revision 511 — TypeScript derivation admission (S12)"
        [ testCase "a projection that refuses the F# keyed walk does not reach the TypeScript backend" (fun () ->
              let request = [ Derivation.KeyedPositions ]

              let construct, _ =
                  Projected.refusal (Projected.derive (Projected.supportWith None None) request Projected.idl)

              Expect.stringContains construct "projected kind 'Gate'" "the F# path refuses over the projection"

              match Gen.typescriptModuleDerived request (checkedOf Projected.idl) Projected.tags with
              | Ok text -> Expect.stringContains text "keyedChildren" "the TypeScript backend admits it"
              | Error e -> failtestf "the TypeScript backend refused: %s" (CodegenError.describe e))

          testCase "without the projection, the two backends admit and refuse alike" (fun () ->
              for request in
                  [ [ Derivation.KeyedPositions ]
                    [ Derivation.Fold "Trigger" ]
                    [ Derivation.StructuralAccess ]
                    [ Derivation.DefaultRecords ] ] do
                  let fs = Projected.derive GenSupport.Empty request Projected.idl

                  let ts =
                      Gen.typescriptModuleDerived request (checkedOf Projected.idl) Projected.tags

                  match fs, ts with
                  | Ok _, Ok _ -> ()
                  | Error a, Error b -> Expect.equal b a (sprintf "%A: one refusal" request)
                  | _ -> failtestf "%A: F# admits %b, TypeScript admits %b" request (Result.isOk fs) (Result.isOk ts)) ]

// ---------------------------------------------------------------------------
// Revision 540 — the slot enumerator over a PARAMETERISED union compiles under nullness checking.
// Its slots are listed at `obj`, and `box` answers `obj | null` once nullness is on, so a consumer
// building with `<Nullable>enable</Nullable>` refused the emission (FS3261). The compiled leg runs
// the emission under `dotnet fsi --checknulls+ --warnaserror+`, and runs the pre-540 spelling
// through the same probe, which must FAIL there, so the probe can tell the fix from the defect.
// ---------------------------------------------------------------------------

module private NullChecked =
    let field name ty opt =
        { Name = name
          Type = ty
          Opt = opt
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = Annotations.Empty }

    let case tag fields =
        { Tag = tag
          Fields = fields
          Annotations = Annotations.Empty
          Hosted = None }

    let kind tag fields =
        { Tag = tag
          Category = "c"
          Fields = fields
          Annotations = Annotations.Empty }

    let binding t = TUnion("Binding", [ t ])

    /// A binding union generic in its value, held directly, optionally, in a list, and on the envelope.
    let idl: Idl =
        { Enums = []
          Unions =
            [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                Name = "Binding"
                Params = [ "T" ]
                Cases =
                  [ case "Lit" [ field "value" (TVar "T") Required ]
                    case "Path" [ field "path" TStr Required ] ]
                Annotations = Annotations.Empty
                Discrimination = UnionDiscrimination.Tagged } ]
          Records = []
          Kinds =
            [ kind
                  "Text"
                  [ field "text" (binding TStr) Required
                    field "size" (binding TInt) Optional
                    field "all" (TList(binding TBool)) Required ]
              kind "Leaf" [ field "x" TStr Required ] ]
          Defaults = []
          NodeFields = [ field "hidden" (binding TBool) Optional ]
          Ops = []
          Wire = WireShape.Default
          Harden = HardenPolicy.Undeclared
          Contracts = [] }

    let emitted () =
        Projected.emitted (
            Gen.fsharpModuleDerived
                GenSupport.Empty
                [ Derivation.KeyedPositions; Derivation.SlotsOf "Binding" ]
                "NullChecked"
                (checkedOf idl)
                [ "Text"; "Leaf" ]
        )

    let probe =
        String.concat
            "\n"
            [ "let n: Node ="
              "    { Id = \"t\""
              "      Kind = NodeKind.Text { Text = Binding.Lit \"a\"; Size = Some(Binding.Path \"p\"); All = [ Binding.Lit true ] }"
              "      Hidden = Some(Binding.Lit false) }"
              "printfn \"slots\t%s\" (slotsOfBinding n |> List.map fst |> String.concat \",\")" ]

    /// Compiled under nullness checking with every warning an error, as a strict consumer builds.
    let compile (moduleText: string) =
        Projected.runFsiWith "--checknulls+ --warnaserror+ " (Projected.scriptOf "NullChecked" moduleText probe)

[<Tests>]
let nullCheckedSlotTests =
    testList
        "Revision 540 - the slot enumerator compiles under nullness checking"
        [ testCase "a parameterised union's slots are upcast to obj, never boxed" (fun _ ->
              let src = NullChecked.emitted ()
              Expect.stringContains src "[ \"text\", (s.Text :> obj) ]" "a direct slot"
              Expect.stringContains src "Some __v -> [ \"size\", (__v :> obj) ]" "an optional slot"
              Expect.stringContains src "List.map (fun __v -> \"all\", (__v :> obj))" "a list of slots"
              Expect.isFalse (src.Contains "box ") "no box in the module")

          testCase
              "compiled with nullness checking and warnings as errors, it compiles and lists every slot; the boxed spelling does not"
              (fun _ ->
                  let src = NullChecked.emitted ()

                  match NullChecked.compile src with
                  | None -> skiptest "dotnet not on PATH - the nullness-checked compile is skipped"
                  | Some(code, out, err) ->
                      Expect.equal code 0 (sprintf "the emission compiles: %s" err)
                      Expect.stringContains out "slots\ttext,size,all,hidden" "kind fields first, then the envelope's"

                  // The pre-540 spelling, through the same probe: it emits, and it does not compile.
                  let boxed =
                      System.Text.RegularExpressions.Regex.Replace(src, @"\(([A-Za-z_.]+) :> obj\)", "box $1")

                  Expect.isTrue (boxed.Contains "box s.Text") "the substitution reached the slots"

                  match NullChecked.compile boxed with
                  | None -> skiptest "dotnet not on PATH"
                  | Some(code, _, err) ->
                      Expect.notEqual code 0 "boxed slots under nullness checking"
                      Expect.stringContains err "FS3261" "the nullness refusal, as recorded") ]

// ---------------------------------------------------------------------------
// Revision 541 — the overridable collecting decoders. A host hands `decode*AllWith` a
// `CollectingDecoders` record copied from `collectingDecoders` with one type overridden, and its
// decoder is the one applied at that type at EVERY depth — through a node list, a record list, a
// node field, a union's own recursion. Before 541 every nested position read the generator's
// private decoder, so an override could reach the root and nothing beneath it.
// ---------------------------------------------------------------------------

module private Overrides =
    let note (id: string) : Node<obj> =
        { Id = id
          Kind =
            NodeKind.Note
                { Text = "n"
                  Priority = Priority.Normal }
          Annotation = None }

    let section (id: string) (children: Node<obj> list) : Node<obj> =
        { Id = id
          Kind =
            NodeKind.Section
                { Title = "t"
                  Children = children
                  Owner = None
                  Estimate = None }
          Annotation = None }

    /// root (Section) > children[0] (Choice) > branches[0].body (Section) > children[0] (Note
    /// `x-deep`); the choice's rule nests `Equals` under `AllOf` and `Not`.
    let tree: Node<obj> =
        section
            "root"
            [ { Id = "choice"
                Kind =
                  NodeKind.Choice
                      { Branches =
                          [ { Label = "b"
                              Body = section "inner" [ note "x-deep" ] } ]
                        Otherwise = note "other"
                        Rule = Rule.AllOf [ Rule.Not(Rule.Equals("k", "v")) ] }
                Annotation = None } ]

    let json () : JVal =
        match Decoder.parse ReadOptions.strict (encodeNode tree) with
        | Ok j -> j
        | Error e -> failwithf "the fixture parses: %A" e

    /// A policy over the generated structure: every `Equals` value upper-cased.
    let upper: CollectingDecoders =
        { collectingDecoders with
            Rule =
                fun self j ->
                    collectingDecoders.Rule self j
                    |> Result.map (function
                        | Rule.Equals(k, v) -> Rule.Equals(k, v.ToUpperInvariant())
                        | r -> r) }

    let refusal: DecodeError =
        { Code = DecodeCode.OutOfRange
          Path = []
          Expected = "an id the host admits"
          Message = "an x- id is the host's" }

    /// A policy over the generated structure: a node whose id starts `x-` is refused.
    let refuseX: CollectingDecoders =
        { collectingDecoders with
            Node =
                fun self j ->
                    match collectingDecoders.Node self j with
                    | Ok n when n.Id.StartsWith("x-", System.StringComparison.Ordinal) -> Error [ refusal ]
                    | r -> r }

    /// A policy over a kind spec: every note's text replaced.
    let renamed: CollectingDecoders =
        { collectingDecoders with
            NoteSpec =
                fun self j ->
                    collectingDecoders.NoteSpec self j
                    |> Result.map (fun s -> { s with Text = "host" }) }

    let choiceRule (n: Node<obj>) =
        match n.Kind with
        | NodeKind.Section s ->
            match s.Children with
            | [ { Kind = NodeKind.Choice c } ] -> Some c.Rule
            | _ -> None
        | _ -> None

    let rec noteTexts (n: Node<obj>) : string list =
        [ match n.Kind with
          | NodeKind.Note s -> yield s.Text
          | _ -> ()
          for c in children n do
              yield! noteTexts c ]

    /// The emitted module of a vocabulary with the structural access and the collecting decoders
    /// requested. A `TFn` placeholder is the vocabulary author's text, spliced verbatim (Revision 460),
    /// and the derivations vocabulary's boxes its closure's result, which nullness checking refuses;
    /// it is upcast here so the compile below judges the emitter's text and nothing else.
    let emitted (name: string) (idl: Idl) =
        Projected
            .emitted(
                Gen.fsharpModuleDerived
                    GenSupport.Empty
                    [ Derivation.StructuralAccess; Derivation.SpecDecoders ]
                    name
                    (checkedOf idl)
                    (idl.Kinds |> List.map _.Tag)
            )
            .Replace("box \"<closure>\"", "(\"<closure>\" :> obj)")

    let strict = "--checknulls+ --warnaserror+ "

    /// A decode result as comparable data: a node holds closures, so it compares by its encoding.
    let render (r: Result<Node<obj>, DecodeError list>) = r |> Result.map encodeNode

[<Tests>]
let collectingOverrideTests =
    testList
        "Revision 541 - the collecting decoders take host decoders at the types a host overrides"
        [ testCase "an override at a union is applied at depth, and the no-override entry is unchanged" (fun _ ->
              let j = Overrides.json ()
              let expected = Rule.AllOf [ Rule.Not(Rule.Equals("k", "V")) ]

              match decodeNodeJsonAllWith Overrides.upper j, decodeNodeJsonAll j with
              | Ok overridden, Ok plain ->
                  Expect.equal (Overrides.choiceRule overridden) (Some expected) "Equals under AllOf > Not"

                  Expect.equal
                      (encodeNode plain)
                      (encodeNode Overrides.tree)
                      "decodeNodeJsonAll is the no-override case"
              | r -> failtestf "both decode: %A" r)

          testCase "an override at the node is applied to a node four positions down, at its path" (fun _ ->
              match decodeNodeJsonAllWith Overrides.refuseX (Overrides.json ()) with
              | Error [ e ] ->
                  Expect.equal e.Message Overrides.refusal.Message "the host's defect"

                  Expect.equal
                      e.Path
                      [ PathSegment.Key "kind"
                        PathSegment.Key "children"
                        PathSegment.Index 0
                        PathSegment.Key "kind"
                        PathSegment.Key "branches"
                        PathSegment.Index 0
                        PathSegment.Key "body"
                        PathSegment.Key "kind"
                        PathSegment.Key "children"
                        PathSegment.Index 0 ]
                      "the defect sits at the nested node"
              | r -> failtestf "one defect, at depth: %A" r)

          testCase "an override at a kind spec is applied wherever a node holds that kind" (fun _ ->
              match decodeNodeJsonAllWith Overrides.renamed (Overrides.json ()) with
              | Ok n -> Expect.equal (Overrides.noteTexts n |> List.distinct) [ "host" ] "every note, at every depth"
              | Error e -> failtestf "decodes: %A" e)

          testCase "the generated record reproduces every no-override entry, clean and defective" (fun _ ->
              let clean = encodeNode Overrides.tree

              let broken =
                  clean.Replace("\"title\":\"t\"", "\"title\":1").Replace("\"label\":\"b\"", "\"label\":2")

              Expect.notEqual broken clean "the fixture is broken"

              for text in [ clean; broken ] do
                  Expect.equal
                      (Overrides.render (decodeNodeAllWith collectingDecoders text))
                      (Overrides.render (decodeNodeAll text))
                      "decodeNodeAll"

              match Decoder.parse ReadOptions.strict broken with
              | Ok j ->
                  Expect.equal
                      (Overrides.render (decodeNodeJsonAllWith collectingDecoders j))
                      (Overrides.render (decodeNodeJsonAll j))
                      "decodeNodeJsonAll"

                  match decodeNodeJsonAll j with
                  | Error es -> Expect.isGreaterThan es.Length 1 "every defect of the broken text"
                  | Ok _ -> failtest "the broken text is refused"
              | Error e -> failtestf "parses: %A" e)

          testCase
              "the emission compiles under nullness checking with warnings as errors, generic unions included"
              (fun _ ->
                  for name, idl in [ "Overridable", DeriveIdl.deriveIdl; "NullChecked", NullChecked.idl ] do
                      let src = Overrides.emitted name idl
                      Expect.stringContains src "type CollectingDecoders =" (name + ": the record")

                      Expect.stringContains
                          src
                          "let decodeNodeJsonAllWith (decoders: CollectingDecoders)"
                          (name + ": the entry")

                      match Projected.runFsiWith Overrides.strict (Projected.scriptOf name src "printfn \"ok\"") with
                      | None -> skiptest "dotnet not on PATH - the nullness-checked compile is skipped"
                      | Some(code, out, err) ->
                          Expect.equal code 0 (sprintf "%s compiles: %s" name err)
                          Expect.stringContains out "ok" (name + " ran")) ]

// ---------------------------------------------------------------------------
// Revision 542 — a union, record or enum annotated as a TYPE: the artifact carries it as an optional
// member, the F# and TypeScript declarations print it above the type, and a type that says
// nothing emits exactly what it always did.
// ---------------------------------------------------------------------------

module TypeAnnotated =

    let doc (text: string) =
        { Annotations.Empty with
            Doc = Some text }

    let unionDoc = "What a rule decides: whether a node is shown."
    let recordDoc = "Who owns a section.\nSecond line, kept verbatim."

    let enumDoc =
        "How urgent a section is. A */ in prose cannot end the TypeScript block."

    let enumAnnotations =
        { doc enumDoc with
            Deprecated =
                Some
                    { Replacement = Some "Measure"
                      Message = None } }

    /// The derivations vocabulary with one union, one record and one enum annotated as a type.
    let idl: Idl =
        let base' = DeriveIdl.deriveIdl

        { base' with
            Unions =
                base'.Unions
                |> List.map (fun u ->
                    if u.Name = "Rule" then
                        { u with Annotations = doc unionDoc }
                    else
                        u)
            Records =
                base'.Records
                |> List.map (fun r ->
                    if r.Name = "Owner" then
                        { r with Annotations = doc recordDoc }
                    else
                        r)
            Enums = base'.Enums |> List.map (fun e -> { e with Annotations = enumAnnotations }) }

    let fsharp (idl: Idl) =
        Projected.emitted (Gen.fsharpModuleWith GenSupport.Empty "TypeAnnotated" (checkedOf idl) (tags idl))

    let typescript (idl: Idl) =
        Projected.emitted (Gen.typescriptDeclarations (checkedOf idl) (tags idl))

    let lines (s: string) =
        s.Replace("\r\n", "\n").Split('\n') |> Array.toList

    /// The lines of `longer` that are not in `shorter`, when `shorter` is `longer` with only those
    /// lines deleted; `None` when anything else differs.
    let added (shorter: string) (longer: string) : string list option =
        let rec go (s: string list) (l: string list) (acc: string list) =
            match s, l with
            | [], rest -> Some(List.rev acc @ rest)
            | _, [] -> None
            | x :: xs, y :: ys when x = y -> go xs ys acc
            | _, y :: ys -> go s ys (y :: acc)

        go (lines shorter) (lines longer) []

    /// The `annotations` members the artifact writes on its unions, records and enums.
    let typeAnnotationKeys (idl: Idl) : int =
        match Artifact.json idl with
        | JObj root ->
            [ "unions"; "records"; "enums" ]
            |> List.sumBy (fun key ->
                match List.tryFind (fun (k, _) -> k = key) root with
                | Some(_, JArr items) ->
                    items
                    |> List.filter (function
                        | JObj ms -> ms |> List.exists (fun (k, _) -> k = "annotations")
                        | _ -> false)
                    |> List.length
                | _ -> 0)
        | _ -> failtest "the artifact is an object"

[<Tests>]
let typeAnnotationTests =
    testList
        "Revision 542 - unions, records and enums annotated as types"
        [ testCase "an annotated artifact round-trips, each type's annotations verbatim" (fun _ ->
              match Artifact.parse (Artifact.render TypeAnnotated.idl) with
              | Error e -> failtestf "the artifact did not read back: %s" e
              | Ok back ->
                  Expect.equal
                      back
                      (checkedOf (Artifact.canonicalise TypeAnnotated.idl))
                      "the read-back vocabulary is the declared one"

                  let union = back.Idl.Unions |> List.find (fun u -> u.Name = "Rule")
                  let record = back.Idl.Records |> List.find (fun r -> r.Name = "Owner")
                  Expect.equal union.Annotations.Doc (Some TypeAnnotated.unionDoc) "the union's doc"

                  Expect.equal
                      record.Annotations.Doc
                      (Some TypeAnnotated.recordDoc)
                      "the record's doc, line break kept"

                  Expect.equal back.Idl.Enums.Head.Annotations TypeAnnotated.enumAnnotations "the enum's whole set"
                  Expect.equal back.Idl.Enums.Head.CaseAnnotations [] "no case annotation was implied")

          testCase "an unannotated type writes no annotations member; each annotated type writes exactly one" (fun _ ->
              Expect.equal
                  (TypeAnnotated.typeAnnotationKeys DeriveIdl.deriveIdl)
                  0
                  "nothing for a type that says nothing"

              Expect.equal (TypeAnnotated.typeAnnotationKeys TypeAnnotated.idl) 3 "one per annotated type"

              match TypeAnnotated.added (Artifact.render DeriveIdl.deriveIdl) (Artifact.render TypeAnnotated.idl) with
              | None -> failtest "the annotated artifact is the unannotated one plus inserted lines"
              | Some extra -> Expect.isNonEmpty extra "the annotations were written")

          testCase "the F# declarations print each type's doc above it, and gain nothing else" (fun _ ->
              let plain = TypeAnnotated.fsharp DeriveIdl.deriveIdl
              let annotated = TypeAnnotated.fsharp TypeAnnotated.idl

              Expect.stringContains
                  annotated
                  ("/// " + TypeAnnotated.unionDoc + "\n[<RequireQualifiedAccess>]\ntype Rule =")
                  "the union's doc sits directly above it"

              Expect.stringContains
                  annotated
                  "/// Who owns a section.\n/// Second line, kept verbatim.\nand Owner ="
                  "the record's doc, one /// line per authored line"

              Expect.stringContains
                  annotated
                  ("/// "
                   + TypeAnnotated.enumDoc
                   + "\n/// **Deprecated.** Use `Measure` instead.\n[<System.Obsolete(")
                  "the enum's doc, its deprecation note, then its attribute"

              Expect.stringContains
                  annotated
                  "#nowarn \"44\""
                  "a deprecated type suppresses the warning in its own layer"

              match TypeAnnotated.added (Snapshots.unstamped plain) (Snapshots.unstamped annotated) with
              | None -> failtest "the annotated module is the unannotated one plus inserted lines"
              | Some extra ->
                  for l in extra do
                      Expect.isTrue
                          (l.StartsWith "///"
                           || l.StartsWith "[<System.Obsolete("
                           || l.StartsWith "#nowarn")
                          (sprintf "an added line is a doc, attribute or suppression line: %s" l))

          testCase "the TypeScript declarations carry each type's doc as a JSDoc block above it" (fun _ ->
              let plain = TypeAnnotated.typescript DeriveIdl.deriveIdl
              let annotated = TypeAnnotated.typescript TypeAnnotated.idl

              Expect.stringContains
                  annotated
                  ("/**\n * " + TypeAnnotated.unionDoc + "\n */\nexport type Rule = ")
                  "the union's block"

              Expect.stringContains
                  annotated
                  "/**\n * Who owns a section.\n * Second line, kept verbatim.\n */\nexport type Owner = "
                  "the record's block"

              Expect.stringContains
                  annotated
                  "/**\n * How urgent a section is. A *\\/ in prose cannot end the TypeScript block.\n * @deprecated Use `Measure` instead.\n */\nexport type Priority = "
                  "the enum's block, its */ broken, its deprecation a JSDoc tag"

              match TypeAnnotated.added (Snapshots.unstamped plain) (Snapshots.unstamped annotated) with
              | None -> failtest "the annotated declarations are the unannotated ones plus inserted lines"
              | Some extra ->
                  for l in extra do
                      Expect.isTrue
                          (l = "/**" || l = " */" || l.StartsWith " * ")
                          (sprintf "an added line is a JSDoc line: %s" l))

          testCase "the annotated F# compiles under nullness checking with warnings as errors" (fun _ ->
              // Through Revision 541's compiled emission (structural access + the collecting decoders,
              // the vocabulary's boxing placeholder upcast), so this judges the emitter's text alone.
              let src = Overrides.emitted "TypeAnnotated" TypeAnnotated.idl

              match
                  Projected.runFsiWith
                      "--checknulls+ --warnaserror+ "
                      (Projected.scriptOf "TypeAnnotated" src "printfn \"ok\"")
              with
              | None -> skiptest "dotnet not on PATH - the nullness-checked compile is skipped"
              | Some(code, out, err) ->
                  Expect.equal code 0 (sprintf "the annotated module compiles: %s" err)
                  Expect.stringContains out "ok" "it ran"

                  // The go-red: without the suppression the deprecated enum's own layer fails
                  // the strict build (FS0044), so the attribute is real and the `#nowarn` is why it passes.
                  let unsuppressed =
                      src.Split('\n')
                      |> Array.filter (fun l -> not (l.StartsWith "#nowarn \"44\""))
                      |> String.concat "\n"

                  match
                      Projected.runFsiWith
                          "--checknulls+ --warnaserror+ "
                          (Projected.scriptOf "TypeAnnotated" unsuppressed "printfn \"ok\"")
                  with
                  | None -> ()
                  | Some(code, _, err) ->
                      Expect.notEqual code 0 "without the suppression the strict build refuses it"
                      Expect.stringContains err "FS0044" "and refuses it for the deprecated type") ]

// ---------------------------------------------------------------------------
// Revision 545 — an OPTIONAL node field is a keyed position, not a child, in the node witness
// whether or not the module requests StructuralAccess. The private witness used to read node
// fields by type alone, so `Hint: Node option` was emitted as `[ s.Hint ]` in the children arm
// and the module refused to compile (FS0001) unless StructuralAccess was requested.
// ---------------------------------------------------------------------------

module private OptionalNode =
    let field name ty opt =
        { Name = name
          Type = ty
          Opt = opt
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = Annotations.Empty }

    let kind tag fields =
        { Tag = tag
          Category = "c"
          Fields = fields
          Annotations = Annotations.Empty }

    /// A kind holding a node and an optional node, one holding only an optional node, and a leaf.
    let idl: Idl =
        { Enums = []
          Unions = []
          Records = []
          Kinds =
            [ kind "Box" [ field "child" TNode Required; field "hint" TNode Optional ]
              kind "Tip" [ field "hint" TNode Optional ]
              kind "Leaf" [ field "label" TStr Required ] ]
          Defaults = []
          NodeFields = []
          Ops = []
          Wire = WireShape.Default
          Harden = HardenPolicy.Undeclared
          Contracts = [] }

    let emitted (ds: Derivation list) =
        Projected.emitted (
            Gen.fsharpModuleDerived GenSupport.Empty ds "OptionalNode" (checkedOf idl) [ "Box"; "Tip"; "Leaf" ]
        )

    let probe =
        String.concat
            "\n"
            [ "let leaf (id: string) : Node = { Id = id; Kind = NodeKind.Leaf { Label = id } }"
              "let box: Node = { Id = \"b\"; Kind = NodeKind.Box { Child = leaf \"c\"; Hint = Some(leaf \"h\") } }"
              "let tip: Node = { Id = \"t\"; Kind = NodeKind.Tip { Hint = Some(leaf \"h\") } }"
              "let ids (ns: Node list) = ns |> List.map (fun n -> n.Id) |> String.concat \",\""
              "printfn \"box\t%s\" (ids (nodeWitness.Children box))"
              "printfn \"tip\t%s\" (ids (nodeWitness.Children tip))"
              "let swapped = nodeWitness.ReplaceChildren box [ leaf \"d\" ]"
              "match swapped.Kind with"
              "| NodeKind.Box s -> printfn \"swapped\t%s\t%s\" s.Child.Id (s.Hint |> Option.map (fun h -> h.Id) |> Option.defaultValue \"-\")"
              "| _ -> printfn \"swapped\tlost\"" ]

    let compile (moduleText: string) =
        Projected.runFsiWith "--checknulls+ --warnaserror+ " (Projected.scriptOf "OptionalNode" moduleText probe)

[<Tests>]
let optionalNodeWitnessTests =
    testList
        "Revision 545 - the node witness treats an optional node field as a keyed position"
        [ for label, ds in
              [ "without StructuralAccess", []
                "with StructuralAccess", [ Derivation.StructuralAccess ] ] do
              testCase (sprintf "%s, the children arm holds only the required node" label) (fun _ ->
                  let src = OptionalNode.emitted ds
                  Expect.stringContains src "| NodeKind.Box s -> [ s.Child ]" "the box's child, and not its hint"
                  Expect.isFalse (src.Contains "[ s.Hint ]") "an optional node is never a child")

              testCase
                  (sprintf "%s, it compiles under nullness checking with warnings as errors and keeps the hint" label)
                  (fun _ ->
                      match OptionalNode.compile (OptionalNode.emitted ds) with
                      | None -> skiptest "dotnet not on PATH - the nullness-checked compile is skipped"
                      | Some(code, out, err) ->
                          Expect.equal code 0 (sprintf "the emission compiles: %s" err)
                          let out = out.Replace("\r\n", "\n")
                          Expect.stringContains out "box\tc\n" "the box's one child"
                          Expect.stringContains out "tip\t\n" "a kind holding only an optional node has no children"
                          Expect.stringContains out "swapped\td\th" "a replacement keeps the keyed hint") ]

// ---------------------------------------------------------------------------
// Revision 562 (DECISIONS.md D230) — the collecting decoders take host decoders at the four positions
// 541 left as leaves: every ENUMERATION, the four JSON SCALARS, every GENERIC union (one generic
// `Decode` per union, so one host decoder covers every instantiation) and every declared member an
// object does not carry (`Absent`), which is where a host's own reading over Core's token surface
// (Revision 467) answers a member null by its position. Each test drives an override at every depth its
// type occurs; the record that overrides nothing answers exactly what the plain entry answers.
// ---------------------------------------------------------------------------

module private Hooks =
    let parse (s: string) =
        match Decoder.parse ReadOptions.strict s with
        | Ok j -> j
        | Error e -> failwithf "the fixture parses: %A" e

    /// `Priority` at four positions: a union case's record (`Trigger.Timer.owner`), a kind spec's
    /// record (`Task.owner`), a kind spec itself (`Note.priority`) and the root kind's record
    /// (`Section.owner`), each spelled `Urgent`, which the vocabulary does not declare.
    let urgentText =
        """{"id":"root","kind":{"$type":"Section","title":"t","children":[{"id":"task","kind":{"$type":"Task","name":"n","due":{"$type":"AllOf","rules":[{"$type":"Not","rule":{"$type":"Equals","key":"k","value":"v"}}]},"trigger":{"$type":"Timer","owner":{"priority":"Urgent"},"every":5,"fire":"<closure>"},"extras":{},"owner":{"name":"o","priority":"Urgent"}}},{"id":"note","kind":{"$type":"Note","text":"x","priority":"Urgent"}}],"owner":{"priority":"Urgent"},"estimate":{"$type":"Hours","amount":2.5}}}"""

    let urgentPaths =
        [ "$.kind.children[0].kind.trigger.owner.priority"
          "$.kind.children[0].kind.owner.priority"
          "$.kind.children[1].kind.priority"
          "$.kind.owner.priority" ]

    let pathOf (p: PathSegment list) =
        "$"
        + (p
           |> List.map (function
               | PathSegment.Key k -> "." + k
               | PathSegment.Index i -> sprintf "[%d]" i)
           |> String.concat "")

    let defects (r: Result<'T, DecodeError list>) =
        match r with
        | Ok _ -> []
        | Error es -> es |> List.map (fun e -> sprintf "%A %s" e.Code (pathOf e.Path))

    /// The UI tier's lenient enum alias, as a host supplies it: `Urgent` reads as `High`.
    let aliasing (calls: int ref) : CollectingDecoders =
        { collectingDecoders with
            Priority =
                fun self j ->
                    calls.Value <- calls.Value + 1

                    match j with
                    | JStr "Urgent" -> Ok Priority.High
                    | _ -> collectingDecoders.Priority self j }

    let rec priorities (n: Node<obj>) : Priority list =
        [ match n.Kind with
          | NodeKind.Section s -> yield! s.Owner |> Option.map _.Priority |> Option.toList
          | NodeKind.Task s ->
              match s.Trigger with
              | Trigger.Timer(o, _, _)
              | Trigger.Signal(o, _, _) -> yield o.Priority
              | Trigger.Manual _ -> ()

              yield s.Owner.Priority
          | NodeKind.Note s -> yield s.Priority
          | _ -> ()
          for c in children n do
              yield! priorities c ]

    /// The scalars a host reads by its own rule: an integral float admitted at an integer slot, and
    /// every string and float rewritten so the test can see where the hook ran.
    let scalars (seen: ResizeArray<string>) : CollectingDecoders =
        { collectingDecoders with
            String =
                fun self j ->
                    seen.Add "string"
                    collectingDecoders.String self j |> Result.map (fun s -> s.ToUpperInvariant())
            Int =
                fun self j ->
                    seen.Add "int"

                    match j with
                    | JFloat f when f = floor f -> Ok(int f)
                    | _ -> collectingDecoders.Int self j
            Float =
                fun self j ->
                    seen.Add "float"
                    collectingDecoders.Float self j |> Result.map (fun f -> f * 2.0) }

    let rec strings (n: Node<obj>) : string list =
        let rec rule (r: Rule) =
            match r with
            | Rule.Equals(k, v) -> [ k; v ]
            | Rule.AllOf rs -> rs |> List.collect rule
            | Rule.Not r -> rule r
            | _ -> []

        [ yield n.Id
          match n.Kind with
          | NodeKind.Section s -> yield s.Title
          | NodeKind.Task s ->
              yield s.Name
              yield! rule s.Due
              yield! s.Owner.Name |> Option.toList
          | NodeKind.Note s -> yield s.Text
          | _ -> ()
          for c in children n do
              yield! strings c ]

    /// A host's reading over Core's token surface (Revision 467): a member `null` is read on the host's
    /// rule and left out of its object, which is remembered (by the object's identity) with the
    /// null's key, so the host's `Absent` can tell a null it read from a member never sent.
    let readWithNulls (text: string) : JVal * (JVal -> string -> bool) =
        let nulls =
            System.Collections.Generic.Dictionary<obj, Set<string>>(HashIdentity.Reference)

        let rec read (r: Reader) : JVal =
            match Reader.peek r with
            | JsonToken.Object ->
                let members = ResizeArray<string * JVal>()
                let nullKeys = ResizeArray<string>()

                r
                |> Reader.members (fun key m ->
                    match Reader.peek m with
                    | JsonToken.Null ->
                        Reader.readNull m
                        nullKeys.Add key
                    | _ -> members.Add(key, read m))

                let o = JObj(List.ofSeq members)

                if nullKeys.Count > 0 then
                    nulls.[box o] <- Set.ofSeq nullKeys

                o
            | JsonToken.Array ->
                let items = ResizeArray<JVal>()
                r |> Reader.items (fun item -> items.Add(read item))
                JArr(List.ofSeq items)
            | _ -> Reader.value r

        match Reader.read ReadOptions.strict read text with
        | Ok j ->
            j,
            fun o key ->
                match nulls.TryGetValue(box o) with
                | true, keys -> keys.Contains key
                | _ -> false
        | Error e -> failwithf "the host's reading refuses: %A" e

    let nullRefusal: DecodeError =
        { Code = DecodeCode.WrongKind
          Path = []
          Expected = "a value"
          Message = "null is not admitted here" }

    /// The host's null rule, by position: a null owner name reads as absent (read-compat); a null at
    /// any other declared member is refused at the null's own path.
    let nullRule (wasNull: JVal -> string -> bool) (asked: ResizeArray<string>) : CollectingDecoders =
        { collectingDecoders with
            Absent =
                fun self holder key o ->
                    if wasNull o key then
                        asked.Add(holder + "." + key)

                        match holder, key with
                        | "Owner", "name" -> Ok None
                        | _ -> Error [ nullRefusal ]
                    else
                        collectingDecoders.Absent self holder key o }

    /// Every hook of the record delegating to the generated decoder: the identity override.
    let identity: CollectingDecoders =
        { collectingDecoders with
            Priority = fun self j -> collectingDecoders.Priority self j
            String = fun self j -> collectingDecoders.String self j
            Int = fun self j -> collectingDecoders.Int self j
            Float = fun self j -> collectingDecoders.Float self j
            Bool = fun self j -> collectingDecoders.Bool self j
            Absent = fun self h k o -> collectingDecoders.Absent self h k o }

    // Mutations of a document: every member dropped, every scalar retyped.
    let rec mutations (j: JVal) : JVal list =
        match j with
        | JObj fs ->
            [ for i in 0 .. fs.Length - 1 do
                  yield JObj(List.removeAt i fs)
                  let k, v = fs.[i]

                  for m in mutations v do
                      yield JObj(List.updateAt i (k, m) fs) ]
        | JArr xs ->
            [ for i in 0 .. xs.Length - 1 do
                  for m in mutations xs.[i] do
                      yield JArr(List.updateAt i m xs) ]
        | JStr _ -> [ JInt 7; JStr "Urgent" ]
        | JInt _ -> [ JStr "x"; JFloat 2.5 ]
        | JFloat _ -> [ JStr "x" ]
        | JBool _ -> [ JStr "x" ]

    /// A generic union over a type parameter at depth (`Each` holds `Binding<'T>` items), at three
    /// instantiations and on the envelope: the host's one generic decoder reads a bare JSON value as
    /// `Lit` and counts the instantiations it was asked at.
    let genericIdl: Idl =
        let binding t = TUnion("Binding", [ t ])

        { NullChecked.idl with
            Unions =
                [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                    Name = "Binding"
                    Params = [ "T" ]
                    Cases =
                      [ NullChecked.case "Lit" [ NullChecked.field "value" (TVar "T") Required ]
                        NullChecked.case "Path" [ NullChecked.field "path" TStr Required ]
                        NullChecked.case "Each" [ NullChecked.field "items" (TList(binding (TVar "T"))) Required ] ]
                    Annotations = Annotations.Empty
                    Discrimination = UnionDiscrimination.Tagged } ] }

    let genericProbe =
        String.concat
            "\n"
            [ "let seen = System.Collections.Generic.List<string>()"
              "let bare ="
              "    { new CollectingBinding with"
              "        member _.Decode<'T>(self: CollectingDecoders, colT: JVal -> Result<'T, DecodeError list>, instT: Instantiation<'T>, j: JVal) : Result<Binding<'T>, DecodeError list> ="
              "            seen.Add(typeof<'T>.Name)"
              "            match j with"
              "            | JObj _ -> collectingDecoders.Binding.Decode(self, colT, instT, j)"
              "            | _ -> colT j |> Result.map Binding.Lit }"
              "let bools = ref 0"
              "let host ="
              "    { collectingDecoders with"
              "        Binding = bare"
              "        Bool ="
              "            fun self j ->"
              "                bools.Value <- bools.Value + 1"
              "                match j with"
              "                | JStr \"yes\" -> Ok true"
              "                | _ -> collectingDecoders.Bool self j }"
              "let text = \"\"\"{\"hidden\":\"yes\",\"id\":\"t\",\"kind\":{\"$type\":\"Text\",\"text\":{\"$type\":\"Each\",\"items\":[\"a\",{\"$type\":\"Each\",\"items\":[\"b\"]}]},\"size\":3,\"all\":[\"yes\",{\"$type\":\"Path\",\"path\":\"p\"}]}}\"\"\""
              "match decodeNodeAllWith host text, decodeNodeAll text with"
              "| Ok n, Error es ->"
              "    printfn \"host\\tok\""
              "    printfn \"plain\\t%d\" es.Length"
              "    printfn \"seen\\t%s\" (seen |> Seq.countBy id |> Seq.sort |> Seq.map (fun (k, c) -> sprintf \"%s=%d\" k c) |> String.concat \",\")"
              "    printfn \"bool\\t%d\" bools.Value"
              "    printfn \"hidden\\t%A\" n.Hidden"
              "    match n.Kind with"
              "    | NodeKind.Text s -> printfn \"text\\t%A\" s.Text"
              "    | _ -> ()"
              "| a, b -> printfn \"unexpected\\t%A\\t%A\" a b" ]

    /// Revision 635 (DECISIONS.md D248) — a generic union at every kind of instantiation the witness
    /// distinguishes: four scalars, a list of scalars, a record, an instantiation that occurs only
    /// inside another generic union (`Pair.Two.scale`), a type parameter passed from one generic union
    /// to another (`Pair.Two.left`) and through its own recursion (`Each`), an argument built over a
    /// type parameter (`Pair.Two.many`, witnessed `Open`), and the envelope.
    let witnessIdl: Idl =
        let binding t = TUnion("Binding", [ t ])

        { NullChecked.idl with
            Unions =
                [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                    Name = "Binding"
                    Params = [ "T" ]
                    Cases =
                      [ NullChecked.case "Lit" [ NullChecked.field "value" (TVar "T") Required ]
                        NullChecked.case "Path" [ NullChecked.field "path" TStr Required ]
                        NullChecked.case "Each" [ NullChecked.field "items" (TList(binding (TVar "T"))) Required ] ]
                    Annotations = Annotations.Empty
                    Discrimination = UnionDiscrimination.Tagged }
                  { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                    Name = "Pair"
                    Params = [ "A" ]
                    Cases =
                      [ NullChecked.case
                            "Two"
                            [ NullChecked.field "left" (binding (TVar "A")) Required
                              NullChecked.field "scale" (binding (TList TFloat)) Required
                              NullChecked.field "many" (binding (TList(TVar "A"))) Required ] ]
                    Annotations = Annotations.Empty
                    Discrimination = UnionDiscrimination.Tagged } ]
            Records =
                [ { Name = "Owner"
                    Params = []
                    Fields = [ NullChecked.field "name" TStr Required ]
                    Annotations = Annotations.Empty
                    Inline = false } ]
            Kinds =
                [ NullChecked.kind
                      "Text"
                      [ NullChecked.field "text" (binding TStr) Required
                        NullChecked.field "size" (binding TFloat) Required
                        NullChecked.field "count" (binding TInt) Required
                        NullChecked.field "all" (TList(binding TBool)) Required
                        NullChecked.field "tags" (binding (TList TStr)) Required
                        NullChecked.field "owner" (binding (TRecord("Owner", []))) Required
                        NullChecked.field "pair" (TUnion("Pair", [ TInt ])) Required ] ] }

    /// The host as a consuming tier writes it: a bare `"=<cell>"` is a selection whose cell is read
    /// into the slot's own type, chosen by the WITNESS (the UI tier's `projectSelectionField<'T>`
    /// chose by `typeof<'T>`, which Fable erases inside the seam's generic body). It records each
    /// witness it is handed, reads each value back out through `out`, and, for the no-override law,
    /// compares the generated record and a delegating host with the plain entry over a document and
    /// its mutations.
    let witnessProbe =
        """
let caseOf (i: Instantiation<'T>) =
    match i with
    | Instantiation.Bool _ -> "Bool"
    | Instantiation.Float _ -> "Float"
    | Instantiation.FloatList _ -> "FloatList"
    | Instantiation.Int _ -> "Int"
    | Instantiation.Owner _ -> "Owner"
    | Instantiation.String _ -> "String"
    | Instantiation.StringList _ -> "StringList"
    | Instantiation.Open -> "Open"

let roundTrips = ref 0

let back (out: 'T -> 'A) (into: 'A -> 'T) (x: 'A) : 'T =
    let v = into x
    if out v = x then roundTrips.Value <- roundTrips.Value + 1
    v

let coerce (i: Instantiation<'T>) (colT: JVal -> Result<'T, DecodeError list>) (cell: string) : Result<'T, DecodeError list> =
    match i with
    | Instantiation.Float(into, out) -> Ok(back out into (System.Double.Parse(cell, System.Globalization.CultureInfo.InvariantCulture)))
    | Instantiation.Int(into, out) -> Ok(back out into (System.Int32.Parse(cell, System.Globalization.CultureInfo.InvariantCulture)))
    | Instantiation.Bool(into, out) -> Ok(back out into (cell = "true"))
    | Instantiation.String(into, out) -> Ok(back out into cell)
    | Instantiation.StringList(into, out) -> Ok(back out into (List.ofArray (cell.Split ',')))
    | Instantiation.FloatList(into, out) -> Ok(back out into [])
    | Instantiation.Owner(into, out) -> Ok(back out into { Name = cell })
    | Instantiation.Open -> colT (JStr cell)

let seen = System.Collections.Generic.List<string>()

let host =
    { collectingDecoders with
        Binding =
            { new CollectingBinding with
                member _.Decode<'T>(self: CollectingDecoders, colT: JVal -> Result<'T, DecodeError list>, instT: Instantiation<'T>, j: JVal) : Result<Binding<'T>, DecodeError list> =
                    seen.Add(caseOf instT)
                    match j with
                    | JStr s when s.StartsWith "=" -> coerce instT colT (s.Substring 1) |> Result.map Binding.Lit
                    | _ -> collectingDecoders.Binding.Decode(self, colT, instT, j) }
        Pair =
            { new CollectingPair with
                member _.Decode<'A>(self: CollectingDecoders, colA: JVal -> Result<'A, DecodeError list>, instA: Instantiation<'A>, j: JVal) : Result<Pair<'A>, DecodeError list> =
                    seen.Add("Pair:" + caseOf instA)
                    collectingDecoders.Pair.Decode(self, colA, instA, j) } }

let delegating =
    { collectingDecoders with
        Binding =
            { new CollectingBinding with
                member _.Decode<'T>(self: CollectingDecoders, colT: JVal -> Result<'T, DecodeError list>, instT: Instantiation<'T>, j: JVal) : Result<Binding<'T>, DecodeError list> =
                    collectingDecoders.Binding.Decode(self, colT, instT, j) }
        Pair =
            { new CollectingPair with
                member _.Decode<'A>(self: CollectingDecoders, colA: JVal -> Result<'A, DecodeError list>, instA: Instantiation<'A>, j: JVal) : Result<Pair<'A>, DecodeError list> =
                    collectingDecoders.Pair.Decode(self, colA, instA, j) } }

let json (s: string) = s.Replace('\'', '"')

let parse (s: string) =
    match Decoder.parse ReadOptions.strict (json s) with
    | Ok j -> j
    | Error e -> failwithf "the fixture parses: %A" e

let rec lits (b: Binding<'T>) : 'T list =
    match b with
    | Binding.Lit v -> [ v ]
    | Binding.Path _ -> []
    | Binding.Each xs -> xs |> List.collect lits

let flag (v: bool) = if v then "true" else "false"
let floats (xs: float list) = xs |> List.map (fun v -> v.ToString(System.Globalization.CultureInfo.InvariantCulture)) |> String.concat ","

let selections =
    "{'hidden':'=true','id':'t','kind':{'$type':'Text','text':'=abc','size':'=2.5','count':'=7','all':['=false',{'$type':'Each','items':['=true']}],'tags':'=a,b','owner':'=o','pair':{'$type':'Two','left':{'$type':'Each','items':['=3']},'scale':'=','many':{'$type':'Lit','value':[1,2]}}}}"

match decodeNodeJsonAllWith host (parse selections) with
| Ok { Kind = NodeKind.Text s; Hidden = hidden } ->
    printfn "seen\t%s" (seen |> Seq.countBy id |> Seq.sort |> Seq.map (fun (k, c) -> sprintf "%s=%d" k c) |> String.concat ",")
    printfn "roundTrips\t%d" roundTrips.Value
    printfn "text\t%s" (lits s.Text |> List.map (fun v -> v + "!") |> String.concat ",")
    printfn "size\t%s" (lits s.Size |> List.map (fun v -> v + 1.0) |> floats)
    printfn "count\t%s" (lits s.Count |> List.map (fun v -> string (v + 1)) |> String.concat ",")
    printfn "all\t%s" (s.All |> List.collect lits |> List.map (not >> flag) |> String.concat ",")
    printfn "hidden\t%s" (hidden |> Option.map lits |> Option.defaultValue [] |> List.map (not >> flag) |> String.concat ",")
    printfn "tags\t%s" (lits s.Tags |> List.map (String.concat "|") |> String.concat ",")
    printfn "owner\t%s" (lits s.Owner |> List.map _.Name |> String.concat ",")
    match s.Pair with
    | Pair.Two(left, scale, many) ->
        printfn "left\t%s" (lits left |> List.map string |> String.concat ",")
        printfn "scale\t%s" (lits scale |> List.map floats |> String.concat "/")
        printfn "many\t%s" (lits many |> List.map (List.map string >> String.concat ";") |> String.concat ",")
| other -> printfn "unexpected\t%A" other

let plain =
    "{'hidden':{'$type':'Lit','value':true},'id':'t','kind':{'$type':'Text','text':{'$type':'Lit','value':'abc'},'size':{'$type':'Each','items':[{'$type':'Lit','value':2.5},{'$type':'Path','path':'p'}]},'count':{'$type':'Lit','value':7},'all':[{'$type':'Lit','value':false}],'tags':{'$type':'Lit','value':['a','b']},'owner':{'$type':'Lit','value':{'name':'o'}},'pair':{'$type':'Two','left':{'$type':'Lit','value':3},'scale':{'$type':'Lit','value':[1.5]},'many':{'$type':'Path','path':'q'}}}}"

let rec mutations (j: JVal) : JVal list =
    match j with
    | JObj fs ->
        [ for i in 0 .. fs.Length - 1 do
              yield JObj(List.removeAt i fs)
              let k, v = fs.[i]
              for m in mutations v do
                  yield JObj(List.updateAt i (k, m) fs) ]
    | JArr xs ->
        [ for i in 0 .. xs.Length - 1 do
              for m in mutations xs.[i] do
                  yield JArr(List.updateAt i m xs) ]
    | JStr _ -> [ JInt 7; JStr "=1" ]
    | JInt _ -> [ JStr "x"; JFloat 2.5 ]
    | JFloat _ -> [ JStr "x" ]
    | JBool _ -> [ JStr "x" ]

let render (r: Result<Node, DecodeError list>) =
    match r with
    | Ok n -> "ok " + encodeNode n
    | Error es -> "refused " + (es |> List.map DecodeError.render |> String.concat " | ")

let pool = parse plain :: mutations (parse plain)
let agree (decoders: CollectingDecoders) = pool |> List.filter (fun x -> render (decodeNodeJsonAllWith decoders x) = render (decodeNodeJsonAll x)) |> List.length
printfn "pool\t%d" pool.Length
printfn "generated\t%d" (agree collectingDecoders)
printfn "delegating\t%d" (agree delegating)
printfn "plainOk\t%b" ((render (decodeNodeJsonAll (parse plain))).StartsWith "ok ")
"""

[<Tests>]
let collectingHookTests =
    testList
        "Revision 562 - the collecting decoders take host decoders at enumerations, scalars, Binding and null"
        [ testCase "an enumeration's override is applied at every position the enumeration occurs" (fun _ ->
              let j = Hooks.parse Hooks.urgentText

              Expect.equal
                  (Hooks.defects (decodeNodeJsonAll j))
                  (Hooks.urgentPaths |> List.map (fun p -> "UnknownTag " + p))
                  "the generated reading refuses the undeclared spelling at all four"

              let calls = ref 0

              match decodeNodeJsonAllWith (Hooks.aliasing calls) j with
              | Ok n ->
                  Expect.equal
                      (Hooks.priorities n)
                      [ Priority.High; Priority.High; Priority.High; Priority.High ]
                      "aliased at each"

                  Expect.equal calls.Value 4 "the host decoder ran once per position"
              | Error es -> failtestf "the alias admits it: %A" (Hooks.defects (Error es)))

          testCase "the scalar overrides are applied at every scalar position, and the node's id is framing" (fun _ ->
              let j =
                  Hooks.parse (Hooks.urgentText.Replace("Urgent", "High").Replace("\"every\":5", "\"every\":5.0"))

              Expect.equal
                  (Hooks.defects (decodeNodeJsonAll j))
                  [ "WrongKind $.kind.children[0].kind.trigger.every" ]
                  "the generated integer reader refuses an integral float"

              let seen = ResizeArray<string>()

              match decodeNodeJsonAllWith (Hooks.scalars seen) j with
              | Ok n ->
                  Expect.equal
                      (Hooks.strings n)
                      [ "root"; "T"; "task"; "N"; "K"; "V"; "O"; "note"; "X" ]
                      "every declared string upper-cased at every depth; the ids are not slots"

                  match n.Kind with
                  | NodeKind.Section s ->
                      Expect.equal s.Estimate (Some(Measure.Hours 5.0)) "the float, through a union case"

                      match s.Children with
                      | { Kind = NodeKind.Task t } :: _ ->
                          match t.Trigger with
                          | Trigger.Timer(_, every, _) -> Expect.equal every 5 "the integral float admitted"
                          | other -> failtestf "a timer: %A" other
                      | other -> failtestf "a task first: %A" other
                  | other -> failtestf "a section: %A" other

                  Expect.equal
                      (seen |> Seq.countBy id |> Seq.sort |> List.ofSeq)
                      [ "float", 1; "int", 1; "string", 6 ]
                      "one call per declared string, integer and float position"
              | Error es -> failtestf "the host's scalars admit it: %A" (Hooks.defects (Error es)))

          testCase "a generic union's one host decoder runs at every instantiation, through a type parameter" (fun _ ->
              let src = Overrides.emitted "Generic" Hooks.genericIdl
              Expect.stringContains src "and CollectingBinding =" "the seam"
              Expect.stringContains src "abstract Decode<'T> :" "generic in the union's parameter"

              Expect.stringContains
                  src
                  "(JVal -> Result<'T, DecodeError list>) * Instantiation<'T> * JVal"
                  "Revision 635: each argument decoder beside its witness"

              match Projected.runFsiWith Overrides.strict (Projected.scriptOf "Generic" src Hooks.genericProbe) with
              | None -> skiptest "dotnet not on PATH - the compiled probe is skipped"
              | Some(code, out, err) ->
                  Expect.equal code 0 (sprintf "the emission and the probe compile: %s" err)

                  let lines =
                      out.Split('\n')
                      |> Array.map _.TrimEnd('\r')
                      |> Array.choose (fun l ->
                          match l.IndexOf '\t' with
                          | -1 -> None
                          | i -> Some(l.Substring(0, i), l.Substring(i + 1)))
                      |> Map.ofArray

                  Expect.equal (lines.TryFind "host") (Some "ok") "the host's reading admits every bare value"
                  Expect.equal (lines.TryFind "plain") (Some "5") "the generated reading refuses each of the five"

                  Expect.equal
                      (lines.TryFind "seen")
                      (Some "Boolean=3,Int32=1,String=4")
                      "asked at string (four, two of them inside Each), int, and bool (the list and the envelope)"

                  Expect.equal
                      (lines.TryFind "bool")
                      (Some "2")
                      "the host's boolean, as the argument decoder at both bool positions"

                  Expect.equal
                      (lines.TryFind "hidden")
                      (Some "Some (Lit true)")
                      "the envelope's Binding<bool>, read through both hooks"

                  Expect.equal
                      (lines.TryFind "text")
                      (Some "Each [Lit \"a\"; Each [Lit \"b\"]]")
                      "the bare items read as Lit beneath Each, at depth")

          testCase "a member null is answered by its position, through the host's reading and Absent" (fun _ ->
              let text =
                  """{"id":"root","kind":{"$type":"Section","title":"t","children":[{"id":"inner","kind":{"$type":"Section","title":null,"children":[],"owner":{"name":null}}}],"owner":{"name":null,"priority":"High"}}}"""

              Expect.isError
                  (Decoder.parse ReadOptions.strict text)
                  "Core's strict parse refuses the document at its first null"

              let j, wasNull = Hooks.readWithNulls text
              let asked = ResizeArray<string>()

              Expect.equal
                  (Hooks.defects (decodeNodeJsonAllWith (Hooks.nullRule wasNull asked) j))
                  [ "WrongKind $.kind.children[0].kind.title" ]
                  "the null title refused at its own path, at depth; both null owner names read as absent"

              Expect.equal
                  (List.ofSeq asked)
                  [ "SectionSpec.title"; "Owner.name"; "Owner.name" ]
                  "Absent asked at each null, by holder and key"

              Expect.equal
                  (Hooks.defects (decodeNodeJsonAll j))
                  [ "MissingField $.kind.children[0].kind.title" ]
                  "the generated Absent reads the erased null as an absent member")

          testCase "Absent can stand a value in for a member, read by the member's own decoder" (fun _ ->
              let j =
                  Hooks.parse """{"id":"n","kind":{"$type":"Section","children":[],"owner":{}}}"""

              let host =
                  { collectingDecoders with
                      Absent =
                          fun self holder key o ->
                              match holder, key with
                              | "SectionSpec", "title" -> Ok(Some(JStr "untitled"))
                              | "Owner", "priority" -> Ok(Some(JStr "Low"))
                              | _ -> collectingDecoders.Absent self holder key o }

              match decodeNodeJsonAllWith host j with
              | Ok { Kind = NodeKind.Section s } ->
                  Expect.equal s.Title "untitled" "a required member stood in"

                  Expect.equal
                      s.Owner
                      (Some { Name = None; Priority = Priority.Low })
                      "an omit-at-default member stood in, read by its enumeration"
              | r -> failtestf "the stand-ins decode: %A" r)

          testCase
              "the record that overrides nothing answers the plain entry, over sampled documents and their mutations"
              (fun _ ->
                  match
                      Sample.trySampleNodes DeriveIdl.deriveIdl (DeriveIdl.deriveIdl.Kinds |> List.map _.Tag) 562 25
                  with
                  | Error f -> failtestf "the vocabulary samples: %A" f
                  | Ok samples ->
                      let mutable n = 0

                      for s in samples do
                          let j =
                              Encode.encode DeriveIdl.deriveIdl s
                              |> Result.defaultWith failtest
                              |> Hooks.parse

                          for x in j :: (Hooks.mutations j |> List.truncate 120) do
                              n <- n + 1
                              let plain = Overrides.render (decodeNodeJsonAll x)

                              Expect.equal
                                  (Overrides.render (decodeNodeJsonAllWith collectingDecoders x))
                                  plain
                                  "the generated record"

                              Expect.equal
                                  (Overrides.render (decodeNodeJsonAllWith Hooks.identity x))
                                  plain
                                  "every hook delegating"

                      Expect.isGreaterThan n 1000 "the pool is not vacuous")

          testCase "a vocabulary type named as a collecting decoder is refused at generation" (fun _ ->
              // An enumeration a selected kind reaches, named as one of the record's own fields.
              let named (name: string) =
                  { DeriveIdl.deriveIdl with
                      Enums = DeriveIdl.deriveIdl.Enums @ [ Declare.enumOf name [ "A" ] ]
                      Kinds =
                          DeriveIdl.deriveIdl.Kinds
                          @ [ NullChecked.kind "Holder" [ NullChecked.field "e" (TEnum name) Required ] ] }

              for name in [ "String"; "Int"; "Float"; "Bool"; "Absent" ] do
                  match
                      Gen.fsharpModuleDerived
                          GenSupport.Empty
                          [ Derivation.SpecDecoders ]
                          "M"
                          (checkedOf (named name))
                          [ "Note"; "Holder" ]
                  with
                  | Error(CodegenError.UnsupportedConstruct(what, _, _)) ->
                      Expect.stringContains what ("'" + name + "'") (name + ": the clash is named")
                  | other -> failtestf "%s: expected a refusal, got %A" name (other |> Result.map ignore)

              let seam =
                  { Hooks.genericIdl with
                      Records =
                          [ { Name = "CollectingBinding"
                              Params = []
                              Fields = []
                              Annotations = Annotations.Empty
                              Inline = false } ]
                      Kinds =
                          Hooks.genericIdl.Kinds
                          @ [ NullChecked.kind
                                  "Holder"
                                  [ NullChecked.field "r" (TRecord("CollectingBinding", [])) Required ] ] }

              match
                  Gen.fsharpModuleDerived
                      GenSupport.Empty
                      [ Derivation.SpecDecoders ]
                      "M"
                      (checkedOf seam)
                      [ "Text"; "Holder" ]
              with
              | Error(CodegenError.UnsupportedConstruct(what, _, _)) ->
                  Expect.stringContains what "CollectingBinding" "the seam's clash is named"
              | other -> failtestf "expected a refusal, got %A" (other |> Result.map ignore)) ]

// ---------------------------------------------------------------------------
// Revision 635 (DECISIONS.md D248) — a generic union's seam receives, beside each argument decoder, the
// argument's WITNESS (`Instantiation<'T>`): a case per concrete type the vocabulary instantiates a
// generic union at, carrying the identity both ways, so a host decoder that depends on the
// instantiation is written without `typeof<'T>`, which Fable erases inside the seam's generic body.
// The Fable leg of the same probe is not run here (this repository runs no Fable compiler, Revision 217);
// D248 records its measurement, and the consuming tier's Fable gate carries it with its adoption.
// ---------------------------------------------------------------------------

[<Tests>]
let instantiationWitnessTests =
    testList
        "Revision 635 - the Binding seam receives a per-instantiation witness"
        [ testCase "the witness's cases are the concrete instantiations, passed at every call site" (fun _ ->
              let src = Overrides.emitted "Witness" Hooks.witnessIdl
              Expect.stringContains src "and [<RequireQualifiedAccess>] Instantiation<'T> =" "the witness type"

              for case, ty in
                  [ "Bool", "bool"
                    "Float", "float"
                    "FloatList", "float list"
                    "Int", "int"
                    "Owner", "Owner"
                    "String", "string"
                    "StringList", "string list" ] do
                  Expect.stringContains
                      src
                      (sprintf "    | %s of into: (%s -> 'T) * out: ('T -> %s)" case ty ty)
                      (case + ": a case carrying the identity both ways")

              Expect.stringContains src "    | Open" "an argument built over a type parameter has no case"

              Expect.stringContains
                  src
                  "__ov.Binding.Decode(__ov, (__ov.Float __ov), Instantiation.Float(id, id), __j)"
                  "a concrete instantiation passes its case"

              Expect.stringContains
                  src
                  "__ov.Binding.Decode(__ov, (cList (__ov.Float __ov)), Instantiation.FloatList(id, id), __j)"
                  "an instantiation that occurs only inside another generic union"

              Expect.stringContains
                  src
                  "__ov.Binding.Decode(__ov, colA, instA, __j)"
                  "a type parameter passes the enclosing decoder's witness to another generic union"

              Expect.stringContains src "__ov.Binding.Decode(__ov, colT, instT, __j)" "and through its own recursion"

              Expect.stringContains
                  src
                  "__ov.Binding.Decode(__ov, (cList colA), Instantiation.Open, __j)"
                  "an argument built over a type parameter is witnessed Open"

              Expect.isFalse (src.Contains "typeof") "no runtime type is asked for"
              Expect.isFalse (src.Contains ":?") "no type test")

          testCase
              "a host decoder that uses the witness is applied at every instantiation and depth; a host that supplies none reads as before"
              (fun _ ->
                  let src = Overrides.emitted "Witness" Hooks.witnessIdl

                  match
                      Projected.runFsiWith Overrides.strict (Projected.scriptOf "Witness" src Hooks.witnessProbe)
                  with
                  | None -> skiptest "dotnet not on PATH - the compiled probe is skipped"
                  | Some(code, out, err) ->
                      Expect.equal code 0 (sprintf "the emission and the probe compile: %s" err)

                      let lines =
                          out.Split('\n')
                          |> Array.map _.TrimEnd('\r')
                          |> Array.choose (fun l ->
                              match l.IndexOf '\t' with
                              | -1 -> None
                              | i -> Some(l.Substring(0, i), l.Substring(i + 1)))
                          |> Map.ofArray

                      let expect key value what =
                          Expect.equal (lines.TryFind key) (Some value) what

                      expect
                          "seen"
                          "Bool=4,Float=1,FloatList=1,Int=3,Open=1,Owner=1,Pair:Int=1,String=1,StringList=1"
                          "each witness at each depth: the envelope and the list's bool, Each's items, the int through Pair to Binding, the instantiation only Pair holds"

                      expect "roundTrips" "10" "every value the host built reads back out through the witness"
                      expect "text" "abc!" "a string"
                      expect "size" "3.5" "a float, coerced from the cell, not the cell's text"
                      expect "count" "8" "an int, coerced"
                      expect "all" "true,false" "a bool in a list and beneath Each"
                      expect "hidden" "false" "the envelope's bool"
                      expect "tags" "a|b" "a list of strings"
                      expect "owner" "o" "a record"
                      expect "left" "3" "the type parameter passed from Pair, beneath Each"
                      expect "scale" "" "the instantiation only Pair holds, the host's placeholder"
                      expect "many" "1;2" "the Open argument read by the generated decoder"
                      expect "plainOk" "true" "the plain document decodes"

                      let pool = lines.TryFind "pool" |> Option.map int |> Option.defaultValue 0
                      Expect.isGreaterThan pool 50 "the pool is not vacuous"

                      expect "generated" (string pool) "the generated record answers the plain entry on every document"

                      expect
                          "delegating"
                          (string pool)
                          "a host delegating at both seams, witness passed through, answers the plain entry on every document")

          testCase "a vocabulary without a generic union emits no witness" (fun _ ->
              match DeriveIdl.generate () with
              | Ok src -> Expect.isFalse (src.Contains "Instantiation") "the derivations vocabulary is unchanged"
              | Error e -> failtestf "the vocabulary generates: %A" e)

          testCase "a vocabulary type the witness would name twice is refused at generation" (fun _ ->
              let refused (idl: Idl) (what: string) =
                  match
                      Gen.fsharpModuleDerived
                          GenSupport.Empty
                          [ Derivation.SpecDecoders ]
                          "M"
                          (checkedOf idl)
                          [ "Text" ]
                  with
                  | Error(CodegenError.UnsupportedConstruct(construct, _, _)) ->
                      Expect.stringContains construct what (what + ": the clash is named")
                  | other -> failtestf "%s: expected a refusal, got %A" what (other |> Result.map ignore)

              // A vocabulary type named as the witness.
              refused
                  { Hooks.witnessIdl with
                      Records =
                          Hooks.witnessIdl.Records
                          @ [ { Name = "Instantiation"
                                Params = []
                                Fields = []
                                Annotations = Annotations.Empty
                                Inline = false } ]
                      Kinds =
                          Hooks.witnessIdl.Kinds
                          |> List.map (fun k ->
                              { k with
                                  Fields =
                                      k.Fields @ [ NullChecked.field "i" (TRecord("Instantiation", [])) Required ] }) }
                  "Instantiation"

              // A record named as the case another instantiation prints to (`FloatList` beside `float list`).
              refused
                  { Hooks.witnessIdl with
                      Records =
                          Hooks.witnessIdl.Records
                          @ [ { Name = "FloatList"
                                Params = []
                                Fields = []
                                Annotations = Annotations.Empty
                                Inline = false } ]
                      Kinds =
                          Hooks.witnessIdl.Kinds
                          |> List.map (fun k ->
                              { k with
                                  Fields =
                                      k.Fields
                                      @ [ NullChecked.field
                                              "list"
                                              (TUnion("Binding", [ TRecord("FloatList", []) ]))
                                              Required ] }) }
                  "Instantiation.FloatList") ]

// ---------------------------------------------------------------------------
// Revision 689 (DECISIONS.md D278) — a per-kind table declared in the support record, emitted as a total
// lookup. Four kinds of evidence: the emission (one exhaustive match a table, no wildcard arm, nothing
// without the request); each refusal, naming the table and the kind; the module compiled under the
// nullness checking a strict consumer builds with, with an arm deleted from the same emission refused by
// that compiler (FS0025), so the probe can tell a total match from a partial one; and the tables through
// `support.json`, both ways.
// ---------------------------------------------------------------------------

module private KindTables =
    /// The projected vocabulary's kinds over its own wire, plus an enum the leaf reaches: `Gate` carries a
    /// handler, so the lookups take `NodeKind<'Msg>`. The handler's decode placeholder is upcast rather than
    /// boxed, as a vocabulary a strict consumer compiles must spell it (Revision 540).
    let idl: Idl =
        { Projected.idl with
            Enums = [ Declare.enumOf "Tone" [ "Info"; "Warn" ] ]
            Unions =
                Projected.idl.Unions
                |> List.map (fun u ->
                    { u with
                        Cases =
                            u.Cases
                            |> List.map (fun c ->
                                { c with
                                    Fields =
                                        c.Fields
                                        |> List.map (fun f ->
                                            match f.Type with
                                            | TFn fn ->
                                                { f with
                                                    Type =
                                                        TFn
                                                            { fn with
                                                                Placeholder =
                                                                    "(fun (_: int) -> (\"<closure>\" :> obj))" } }
                                            | _ -> f) }) })
            Kinds =
                Projected.idl.Kinds
                |> List.map (fun k ->
                    if k.Tag = "Leaf" then
                        { k with
                            Fields = k.Fields @ [ Projected.opt "tone" (TEnum "Tone") ] }
                    else
                        k) }

    let tags = [ "Gate"; "Leaf" ]

    let tables: Map<string, KindTable> =
        Map.ofList
            [ "kindClass", KindTable.Text [ "Gate", "fuaran-kind-gate"; "Leaf", "fuaran-kind-leaf" ]
              "isFlow", KindTable.Bool [ "Gate", true; "Leaf", false ]
              "childField", KindTable.OptionalField [ "Gate", Some "body"; "Leaf", None ]
              "updatable", KindTable.Texts [ "Gate", [ "Body"; "Steps" ]; "Leaf", [] ]
              "tone", KindTable.Enum("Tone", [ "Gate", "Info"; "Leaf", "Warn" ]) ]

    let supportWith (ts: Map<string, KindTable>) =
        { GenSupport.Empty with
            KindTables = ts }

    let requests =
        [ "kindClass"; "isFlow"; "childField"; "updatable"; "tone" ]
        |> List.map Derivation.KindTable

    let deriveWith (ts: Map<string, KindTable>) (ds: Derivation list) =
        Gen.fsharpModuleDerived (supportWith ts) ds "KindTabled" (checkedOf idl) tags

    /// One table replaced, the others as declared, every table requested.
    let withTable (name: string) (t: KindTable) =
        deriveWith (Map.add name t tables) requests

    let construct (r: Result<string, CodegenError>) = fst (Projected.refusal r)

    let probe =
        String.concat
            "\n"
            [ "let leaf: Node<string> = { Id = \"l\"; Kind = NodeKind.Leaf { Text = \"s\"; Tone = None } }"
              "let gate: Node<string> ="
              "    { Id = \"g\""
              "      Kind = NodeKind.Gate { Body = leaf; Steps = []; Rule = None; Trigger = Trigger.Manual \"m\" } }"
              "for n in [ gate; leaf ] do"
              "    let field = match KindTables.childField n.Kind with Some f -> f | None -> \"-\""
              "    let updatable = String.concat \",\" (KindTables.updatable n.Kind)"
              "    let tone = sprintf \"%A\" (KindTables.tone n.Kind)"
              "    printfn \"row\\t%s\\t%s\\t%b\\t%s\\t%s\\t%s\" n.Id (KindTables.kindClass n.Kind) (KindTables.isFlow n.Kind) field updatable tone" ]

    let compile (moduleText: string) =
        Projected.runFsiWith "--checknulls+ --warnaserror+ " (Projected.scriptOf "KindTabled" moduleText probe)

    let document (ts: Map<string, KindTable>) : SupportDocument =
        { SupportDocument.Empty with
            Support = supportWith ts }

    let count (s: string) (sub: string) =
        (s.Length - s.Replace(sub, "").Length) / sub.Length

[<Tests>]
let kindTableTests =
    testList
        "Revision 689 - a per-kind table declared in the support record, emitted as a total lookup"
        [ testCase "each table is one exhaustive match over the module's kinds, with no wildcard arm" (fun _ ->
              let src =
                  Projected.emitted (KindTables.deriveWith KindTables.tables KindTables.requests)

              let at = src.IndexOf "module KindTables ="
              Expect.isGreaterThanOrEqual at 0 "the tables module"
              let tables = src.Substring at

              for line in
                  [ "    let kindClass (k: NodeKind<'Msg>) : string ="
                    "        | NodeKind.Gate _ -> \"fuaran-kind-gate\""
                    "        | NodeKind.Leaf _ -> \"fuaran-kind-leaf\""
                    "    let isFlow (k: NodeKind<'Msg>) : bool ="
                    "        | NodeKind.Leaf _ -> false"
                    "    let childField (k: NodeKind<'Msg>) : string option ="
                    "        | NodeKind.Gate _ -> Some \"body\""
                    "        | NodeKind.Leaf _ -> None"
                    "    let updatable (k: NodeKind<'Msg>) : string list ="
                    "        | NodeKind.Gate _ -> [ \"Body\"; \"Steps\" ]"
                    "        | NodeKind.Leaf _ -> []"
                    "    let tone (k: NodeKind<'Msg>) : Tone ="
                    "        | NodeKind.Gate _ -> Tone.Info" ] do
                  Expect.stringContains tables line line

              Expect.isFalse (tables.Contains "| _ ->") "no wildcard arm"
              Expect.equal (KindTables.count tables "        | NodeKind.") 10 "two arms in each of five tables")

          testCase "a table no request names emits nothing, and a request emits each table once" (fun _ ->
              let none = Projected.emitted (KindTables.deriveWith Map.empty [])
              let unrequested = Projected.emitted (KindTables.deriveWith KindTables.tables [])
              Expect.equal unrequested none "declared and not requested is the module without tables"

              let twice =
                  Projected.emitted (
                      KindTables.deriveWith
                          KindTables.tables
                          [ Derivation.KindTable "isFlow"; Derivation.KindTable "isFlow" ]
                  )

              Expect.equal (KindTables.count twice "let isFlow ") 1 "one lookup"
              Expect.isFalse (twice.Contains "let kindClass ") "only the requested table")

          testCase "each refusal names the table, and the kind where a row is at fault" (fun _ ->
              let refusals =
                  [ "an undeclared table",
                    KindTables.deriveWith KindTables.tables [ Derivation.KindTable "ghost" ],
                    "the kind table `ghost`"
                    "a missing kind",
                    KindTables.withTable "kindClass" (KindTable.Text [ "Gate", "g" ]),
                    "the kind `Leaf` in the kind table `kindClass`"
                    "an unknown kind",
                    KindTables.withTable "isFlow" (KindTable.Bool [ "Gate", true; "Leaf", false; "Ghost", true ]),
                    "the kind `Ghost` in the kind table `isFlow`"
                    "a duplicate row",
                    KindTables.withTable "isFlow" (KindTable.Bool [ "Gate", true; "Leaf", false; "Gate", false ]),
                    "the kind `Gate` in the kind table `isFlow`"
                    "a field the kind does not declare",
                    KindTables.withTable
                        "childField"
                        (KindTable.OptionalField [ "Gate", Some "body"; "Leaf", Some "body" ]),
                    "the kind `Leaf` in the kind table `childField`"
                    "a case the enum does not declare",
                    KindTables.withTable "tone" (KindTable.Enum("Tone", [ "Gate", "Info"; "Leaf", "Loud" ])),
                    "the kind `Leaf` in the kind table `tone`"
                    "an enum the vocabulary does not declare",
                    KindTables.withTable "tone" (KindTable.Enum("Colour", [ "Gate", "Red"; "Leaf", "Red" ])),
                    "the enum `Colour` of the kind table `tone`"
                    "a name that is not an identifier",
                    KindTables.deriveWith
                        (Map.add "kind-class" (KindTable.Text [ "Gate", "g"; "Leaf", "l" ]) KindTables.tables)
                        [ Derivation.KindTable "kind-class" ],
                    "the kind table `kind-class`" ]

              for (what, result, construct) in refusals do
                  Expect.equal (KindTables.construct result) construct what

              // A row for a kind the vocabulary declares and the selection does not emit is not read; a selection
              // that emits a kind the table has no row for is refused.
              let leafOnly =
                  Gen.fsharpModuleDerived
                      (KindTables.supportWith KindTables.tables)
                      [ Derivation.KindTable "kindClass" ]
                      "KindTabled"
                      (checkedOf KindTables.idl)
                      [ "Leaf" ]

              Expect.isOk leafOnly "the Gate row is declared and not emitted"

              let construct, principle =
                  Projected.refusal (
                      Gen.fsharpModuleDerived
                          (KindTables.supportWith (Map.ofList [ "kindClass", KindTable.Text [ "Leaf", "l" ] ]))
                          [ Derivation.KindTable "kindClass" ]
                          "KindTabled"
                          (checkedOf KindTables.idl)
                          KindTables.tags
                  )

              Expect.equal construct "the kind `Gate` in the kind table `kindClass`" "the missing kind"
              Expect.stringContains principle "total" "the principle names totality")

          testCase "the TypeScript backend refuses a table request by name" (fun _ ->
              let request = [ Derivation.KindTable "kindClass" ]

              for result in
                  [ Gen.typescriptModuleDerived request (checkedOf KindTables.idl) KindTables.tags
                    Gen.typescriptDeclarationsDerived request (checkedOf KindTables.idl) KindTables.tags ] do
                  Expect.equal (KindTables.construct result) "the kind table `kindClass`" "refused by name")

          testCase
              "compiled with nullness checking and warnings as errors, it answers every row; with an arm deleted it does not compile"
              (fun _ ->
                  let src =
                      Projected.emitted (KindTables.deriveWith KindTables.tables KindTables.requests)

                  match KindTables.compile src with
                  | None -> skiptest "dotnet not on PATH - the nullness-checked compile is skipped"
                  | Some(code, out, err) ->
                      Expect.equal code 0 (sprintf "the emission compiles: %s" err)

                      Expect.stringContains
                          out
                          "row\tg\tfuaran-kind-gate\ttrue\tbody\tBody,Steps\tInfo"
                          "the gate's row"

                      Expect.stringContains out "row\tl\tfuaran-kind-leaf\tfalse\t-\t\tWarn" "the leaf's row"

                  // The same emission with one arm deleted: the compiler refuses the incomplete match, so the probe
                  // can tell a total lookup from a partial one.
                  let arm = "        | NodeKind.Leaf _ -> \"fuaran-kind-leaf\"\n"
                  Expect.stringContains src arm "the arm to delete"

                  match KindTables.compile (src.Replace(arm, "")) with
                  | None -> skiptest "dotnet not on PATH"
                  | Some(code, _, err) ->
                      Expect.notEqual code 0 "a lookup missing an arm"
                      Expect.stringContains err "FS0025" "the incomplete-match refusal")

          testCase "support.json carries the tables both ways, and a document without them is unchanged" (fun _ ->
              let text = SupportArtifact.render (KindTables.document KindTables.tables)

              match SupportArtifact.parse text with
              | Error e -> failtestf "the rendered document reads back: %s" e
              | Ok back ->
                  Expect.equal back.Support.KindTables KindTables.tables "the same tables"
                  Expect.equal (SupportArtifact.render back) text "and the same bytes"

              Expect.stringContains text "\"column\": \"optionalField\"" "the column is named"

              Expect.isFalse
                  ((SupportArtifact.render SupportDocument.Empty).Contains "kindTables")
                  "no key without tables")

          testCase "the support reader refuses an unknown column, a value of another type and a repeated name" (fun _ ->
              let read (tables: string) =
                  SupportArtifact.parse ("{ \"version\": 1, \"kindTables\": [ " + tables + " ] }")

              let refused (what: string) (tables: string) (fragment: string) =
                  match read tables with
                  | Ok _ -> failtestf "%s: read" what
                  | Error e -> Expect.stringContains e fragment what

              refused "an unknown column" "{ \"name\": \"t\", \"column\": \"number\", \"rows\": [] }" "UnknownTag"

              refused
                  "a bool row holding a string"
                  "{ \"name\": \"t\", \"column\": \"bool\", \"rows\": [ { \"kind\": \"Gate\", \"value\": \"yes\" } ] }"
                  "WrongKind"

              refused
                  "two tables of one name"
                  "{ \"name\": \"t\", \"column\": \"text\", \"rows\": [] }, { \"name\": \"t\", \"column\": \"bool\", \"rows\": [] }"
                  "a second table named t"

              match
                  read "{ \"name\": \"t\", \"column\": \"optionalField\", \"rows\": [ { \"kind\": \"Leaf\" } ] }"
              with
              | Ok doc ->
                  Expect.equal
                      doc.Support.KindTables
                      (Map.ofList [ "t", KindTable.OptionalField [ "Leaf", None ] ])
                      "a row with no value names no field"
              | Error e -> failtestf "an optional-field row without a value reads: %s" e) ]

// ---------------------------------------------------------------------------
// Revision 881 (DECISIONS.md D312) — a generated fold visits every value where its bytes start in the
// canonical document, on both hosts: a value before the values it holds, a holder's members in the
// order the writer writes their keys, a presence-keyed value at the first key its case writes. Each
// host is run over named documents and over a drawn sample whose every value is labelled with the
// order its bytes start in: the F# module under `dotnet fsi`, the TypeScript module under node.
// ---------------------------------------------------------------------------

module internal DocumentOrder =

    let f name t opt : IdlField =
        { Name = name
          Type = t
          Opt = opt
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = Annotations.Empty }

    let kind tag fields : IdlKind =
        { Tag = tag
          Category = "test"
          Fields = fields
          Annotations = Annotations.Empty }

    let case tag fields : IdlUnionCase =
        { Hosted = None
          Tag = tag
          Fields = fields
          Annotations = Annotations.Empty }

    /// A presence-keyed union, each case keyed by its first member, `synth` naming what a case writes beside its own.
    let keyed name (cases: IdlUnionCase list) (synth: (string * (string * IdlValue) list) list) : IdlUnion =
        { Name = name
          Params = []
          Cases = cases
          Annotations = Annotations.Empty
          TagRule = UnionTagRule.CaseName
          Discrimination =
            UnionDiscrimination.ByPresence
                [ for c in cases ->
                      { Case = c.Tag
                        Key = c.Fields.Head.Name
                        Synthesised =
                          synth
                          |> List.tryFind (fst >> (=) c.Tag)
                          |> Option.map snd
                          |> Option.defaultValue [] } ] }

    let record name fields : IdlRecord =
        { Name = name
          Params = []
          Fields = fields
          Annotations = Annotations.Empty
          Inline = false }

    let vocab kinds unions records : Idl =
        { Kinds = kinds
          Unions = unions
          Enums = []
          Records = records
          Defaults = []
          NodeFields = []
          Ops = []
          Wire = WireShape.Default
          Harden = HardenPolicy.Undeclared
          Contracts = [] }

    let declared (i: Idl) =
        { i with
            Wire =
                { i.Wire with
                    KeyOrder = KeyOrder.Declared } }

    let tree = TUnion("Tree", [])
    let r = TRecord("R", [])
    let holder = record "R" [ f "x" tree Optional; f "y" (TList r) Required ]
    let ab = case "A" [ f "ka" TStr Required; f "z" r Required ]

    /// The probe shape: `R { x: Tree? (A { ka; z: R } | B { kb }); y: R list }`, a kind holding `Tree`.
    let probe =
        vocab
            [ kind "K" [ f "x" tree Required ] ]
            [ keyed "Tree" [ ab; case "B" [ f "kb" TInt Required ] ] [] ]
            [ holder ]

    /// `R` also holds the presence-keyed `V`, which holds no `Tree`, beside `x` and `y`.
    let twoInline =
        vocab
            [ kind "K" [ f "x" tree Required ] ]
            [ keyed "Tree" [ ab; case "B" [ f "kb" TInt Required ] ] []
              keyed "V" [ case "P" [ f "p" TInt Required ]; case "Q" [ f "q" TStr Required ] ] [] ]
            [ record
                  "R"
                  [ f "x" tree Optional
                    f "w" (TUnion("V", [])) Optional
                    f "y" (TList r) Required ] ]

    /// `Chain` through the record `LinkBox { label; next: Chain? }`, as the layout vocabulary holds it.
    let chain =
        let box = TRecord("LinkBox", [])
        let ch = TUnion("Chain", [])

        vocab
            [ kind "K" [ f "x" ch Required ] ]
            [ keyed
                  "Chain"
                  [ case "Link" [ f "link" box Required ]
                    case "Stop" [ f "stop" TStr Required ] ]
                  [] ]
            [ record "LinkBox" [ f "label" TStr Required; f "next" ch Optional ] ]

    /// The members a case writes before its key: `A` synthesises `ab`; `B` writes `aa` only away from its
    /// default and `ab` only when present, both sorting before `R`'s `b`, which sorts before `kb`.
    let early =
        vocab
            [ kind "K" [ f "x" tree Required ] ]
            [ keyed
                  "Tree"
                  [ ab
                    case
                        "B"
                        [ f "kb" TInt Required
                          f "aa" TInt (OmitDefault(VInt 0))
                          f "ab" TStr Optional
                          f "zb" r Optional ] ]
                  [ "A", [ "ab", VStr "s" ] ] ]
            [ record "R" [ f "x" tree Optional; f "b" (TList r) Required ] ]

    /// The shape an entry ignoring the default test misorders: `B { kb; aa omitted at 0 }` on `R` beside `b`.
    let omitted =
        vocab
            [ kind "K" [ f "r" r Required ] ]
            [ keyed "Tree" [ ab; case "B" [ f "kb" TInt Required; f "aa" TInt (OmitDefault(VInt 0)) ] ] [] ]
            [ record "R" [ f "x" tree Optional; f "b" (TList r) Required ] ]

    /// Under `Declared`, `B` declares `q` before `p` and writes them in its roster's order, `p` first.
    let roster =
        declared (
            vocab
                [ kind "K" [ f "x" tree Required ] ]
                [ keyed
                      "Tree"
                      [ case "A" [ f "ka" TStr Required; f "p" r Optional; f "q" r Optional ]
                        case "B" [ f "kb" TInt Required; f "q" r Optional; f "p" r Optional ] ]
                      [] ]
                [ holder ]
        )

    /// A vocabulary with how each host labels a value of its union and reaches the value folded.
    type Shape =
        { Name: string
          Idl: Idl
          Union: string
          FsLabel: string
          TsLabel: string
          FsRoot: string
          TsRoot: string }

    let private treeShape name idl =
        { Name = name
          Idl = idl
          Union = "Tree"
          FsLabel = "match x with Tree.A(ka = a) -> \"A\" + a | Tree.B(kb = b) -> \"B\" + string b"
          TsLabel = "(t.ka !== undefined ? 'A' + t.ka : 'B' + t.kb)"
          FsRoot = "s.X"
          TsRoot = "r.value.kind" }

    let shapes =
        [ treeShape "probe" probe
          treeShape "twoInline" twoInline
          { treeShape "chain" chain with
              Union = "Chain"
              FsLabel = "match x with Chain.Link(link = b) -> \"Link\" + b.Label | Chain.Stop(stop = s) -> \"Stop\" + s"
              TsLabel = "(t.link !== undefined ? 'Link' + t.link.label : 'Stop' + t.stop)" }
          treeShape "early" early
          treeShape "probeDeclared" (declared probe)
          treeShape "earlyDeclared" (declared early)
          treeShape "roster" roster
          { treeShape "omitted" omitted with
              FsRoot = "s.R.X.Value"
              TsRoot = "r.value.kind.r" } ]

    let shape name =
        shapes |> List.find (fun s -> s.Name = name)

    /// A tagged union whose case declares its members out of key order, and a record that does.
    let tagged =
        let t = TUnion("Tree", [])

        let cases =
            [ case "Leaf" [ f "n" TInt Required ]
              case "Pair" [ f "n" TInt Required; f "second" t Optional; f "first" t Optional ]
              case "Box" [ f "n" TInt Required; f "r" r Optional ] ]

        vocab
            [ kind "K" [ f "x" t Required ] ]
            [ { keyed "Tree" cases [] with
                  Discrimination = UnionDiscrimination.Tagged } ]
            [ record "R" [ f "y" t Optional; f "x" (TList t) Required ] ]

    let tShape =
        { treeShape "tagged" tagged with
            FsLabel =
                "match x with Tree.Leaf(n = n) -> \"Leaf\" + string n | Tree.Pair(n = n) -> \"Pair\" + string n | Tree.Box(n = n) -> \"Box\" + string n"
            TsLabel = "(t.$type + t.n)"
            TsRoot = "r.value.kind.x" }

    let all = tShape :: shapes

    /// The documents `count` draws at `seed` give, each value of the union labelled by its case and the
    /// order its bytes start in, with the visit that order is; and how many lay a presence-keyed union
    /// beside another member holding a value of it.
    let draw (s: Shape) (seed: int) (count: int) : (string * string) list * int =
        let idl = s.Idl
        let u = idl.Unions |> List.find (fun u -> u.Name = s.Union)

        let rules =
            match u.Discrimination with
            | UnionDiscrimination.ByPresence ks -> ks
            | UnionDiscrimination.Tagged -> []

        let caseOf (k: KeyedCase) =
            u.Cases |> List.find (fun c -> c.Tag = k.Case)

        let fieldsOf n =
            (idl.Records |> List.find (fun r -> r.Name = n)).Fields

        let laid (f: IdlField) =
            not rules.IsEmpty && f.Type = TUnion(u.Name, [])

        let inOrder (ms: (string * JVal) list) =
            match idl.Wire.KeyOrder with
            | KeyOrder.Sorted -> ms |> List.sortWith (fun (a, _) (b, _) -> System.String.CompareOrdinal(a, b))
            | KeyOrder.Declared -> ms

        let relabel (n: int) (j: JVal) =
            match j with
            | JStr _ -> JStr(string n)
            | JInt _ -> JInt n
            | JObj ms -> JObj(ms |> List.map (fun (k, v) -> if k = "label" then k, JStr(string n) else k, v))
            | other -> failtestf "no label at %A" other

        let mutable beside = 0

        let one (v: IdlValue) =
            let labels = ResizeArray<string>()
            let mutable besideHere = false

            let next (tag: string) =
                labels.Add(tag + string labels.Count)
                labels.Count - 1

            let rec walkT (t: IdlType) (j: JVal) =
                match t, j with
                | TRecord(n, _), JObj ms -> JObj(walkHolder (fieldsOf n) ms)
                | TList i, JArr xs -> JArr(xs |> List.map (walkT i))
                | TUnion(n, _), JObj ms when n = u.Name && rules.IsEmpty ->
                    let c = u.Cases |> List.find (fun c -> List.contains ("$type", JStr c.Tag) ms)

                    let n = next c.Tag

                    walkHolder c.Fields ms
                    |> List.map (fun (k, v) -> if k = "n" then k, JInt n else k, v)
                    |> JObj
                | _ -> j

            and walkHolder (fields: IdlField list) (ms: (string * JVal) list) =
                let ms = inOrder ms
                let present = ms |> List.map fst |> Set.ofList

                let picked =
                    if List.exists laid fields then
                        let cands = rules |> List.filter (fun k -> present.Contains k.Key)

                        cands
                        |> List.filter (fun k ->
                            not (cands |> List.exists (fun o -> o.Synthesised |> List.exists (fst >> (=) k.Key))))
                        |> List.tryExactlyOne
                    else
                        None

                let written =
                    match picked with
                    | Some k ->
                        Set.ofList ((caseOf k).Fields |> List.map _.Name)
                        + Set.ofList (List.map fst k.Synthesised)
                    | None -> Set.empty

                let mutable label = None

                let walked =
                    [ for k, j in ms do
                          if label.IsNone && written.Contains k then
                              label <- Some(next (caseOf picked.Value).Tag)

                          let before = labels.Count

                          let t =
                              match fields |> List.tryFind (fun f -> f.Name = k && not (laid f)) with
                              | Some f -> Some f.Type
                              | None ->
                                  picked
                                  |> Option.bind (fun p -> (caseOf p).Fields |> List.tryFind (fun f -> f.Name = k))
                                  |> Option.map _.Type

                          let j = t |> Option.map (fun t -> walkT t j) |> Option.defaultValue j

                          if picked.IsSome && not (written.Contains k) && labels.Count > before then
                              besideHere <- true

                          yield k, j ]

                match picked, label with
                | Some p, Some n -> walked |> List.map (fun (k, j) -> if k = p.Key then k, relabel n j else k, j)
                | _ -> walked

            let text = Encode.encode idl v |> Result.defaultWith failtest

            match Json.parse text with
            | Ok(JObj top) ->
                let top =
                    top
                    |> List.map (fun (k, j) ->
                        match k, j with
                        | "kind", JObj ms -> k, JObj(walkHolder idl.Kinds.Head.Fields ms)
                        | _ -> k, j)

                if besideHere then
                    beside <- beside + 1

                let render =
                    match idl.Wire.KeyOrder with
                    | KeyOrder.Sorted -> Rendering.CrossHost
                    | KeyOrder.Declared -> Rendering.Declared

                Canonical.write render (JObj top), String.concat "," labels
            | other -> failtestf "the drawn document reads %A" other

        match Sample.trySampleNodes idl [ "K" ] seed count with
        | Ok values ->
            let docs = values |> List.map one
            docs, beside
        | Error e -> failtestf "%s: the sampler refused %A" s.Name e

    /// The documents named for each vocabulary, with the visit each must answer.
    let named: Map<string, (string * string * string) list> =
        let doc (kind: string) =
            "{\"id\":\"n\",\"kind\":{\"$type\":\"K\"," + kind + "}}"

        Map.ofList
            [ "probe",
              [ "premise",
                doc "\"ka\":\"1\",\"z\":{\"ka\":\"2\",\"y\":[{\"kb\":3,\"y\":[]}],\"z\":{\"kb\":5,\"y\":[]}}",
                "A1,A2,B3,B5" ]
              "twoInline",
              [ "beside",
                doc
                    "\"ka\":\"1\",\"z\":{\"ka\":\"2\",\"p\":7,\"y\":[{\"kb\":3,\"q\":\"w\",\"y\":[]}],\"z\":{\"kb\":5,\"y\":[]}}",
                "A1,A2,B3,B5" ]
              "chain",
              [ "links", doc "\"link\":{\"label\":\"a\",\"link\":{\"label\":\"b\",\"stop\":\"c\"}}", "Linka,Linkb,Stopc" ]
              "omitted",
              [ "at its default",
                doc "\"r\":{\"b\":[],\"ka\":\"0\",\"z\":{\"b\":[{\"b\":[],\"kb\":1}],\"kb\":2}}",
                "A0,B1,B2"
                "away from its default",
                doc "\"r\":{\"b\":[],\"ka\":\"0\",\"z\":{\"aa\":4,\"b\":[{\"b\":[],\"kb\":1}],\"kb\":2}}",
                "A0,B2,B1" ]
              "roster",
              [ "roster order", doc "\"p\":{\"ka\":\"2\",\"y\":[]},\"q\":{\"kb\":3,\"y\":[]},\"kb\":1", "B1,A2,B3" ]
              "tagged",
              [ "pair",
                doc
                    "\"x\":{\"$type\":\"Pair\",\"first\":{\"$type\":\"Leaf\",\"n\":1},\"n\":0,\"second\":{\"$type\":\"Leaf\",\"n\":2}}",
                "Pair0,Leaf1,Leaf2"
                "box",
                doc
                    "\"x\":{\"$type\":\"Box\",\"n\":0,\"r\":{\"x\":[{\"$type\":\"Leaf\",\"n\":1}],\"y\":{\"$type\":\"Leaf\",\"n\":2}}}",
                "Box0,Leaf1,Leaf2" ] ]

    /// The seed and the number of draws per vocabulary the drawn property runs. Two vocabularies are not
    /// drawn: `omitted` folds from a value its kind holds through a record, so a draw holds values the fold
    /// does not reach; the sampler refuses `roster`, whose cases share members.
    let seed, draws = 881, 40

    let isDrawn (s: Shape) =
        s.Name <> "omitted" && s.Name <> "roster"

    /// Every vocabulary's documents, named and drawn, with the visit each must answer; and the draws
    /// that lay a presence-keyed union beside another member holding it.
    let documents =
        lazy
            [ for s in all ->
                  let drawn, beside = if isDrawn s then draw s seed draws else [], 0

                  s,
                  (named |> Map.tryFind s.Name |> Option.defaultValue [])
                  @ (drawn |> List.mapi (fun i (text, visit) -> sprintf "draw %d" i, text, visit)),
                  beside ]

    let private fsHarness (s: Shape) (docs: (string * string * string) list) =
        [ yield sprintf "let __label (x: %s) : string = %s" s.Union s.FsLabel
          yield "let __visit (text: string) ="
          yield "    match decodeNode text with"
          yield "    | Ok n ->"
          yield "        match n.Kind with"
          yield
              sprintf
                  "        | NodeKind.K s -> %s.fold (fun acc x -> __label x :: acc) [] (%s) |> List.rev |> String.concat \",\""
                  s.Union
                  s.FsRoot
          yield "    | Error e -> sprintf \"DECODE %A\" e"
          yield "let __docs = ["
          for name, text, _ in docs do
              yield sprintf "    (\"%s\", \"\"\"%s\"\"\")" name text
          yield "  ]"
          yield "for name, text in __docs do printfn \"visit %s\\t%s\" name (__visit text)" ]
        |> String.concat "\n"

    let private tsHarness (s: Shape) (docs: (string * string * string) list) =
        let docs =
            System.Text.Json.JsonSerializer.Serialize(docs |> List.map (fun (n, t, _) -> [| n; t |]))

        [ sprintf "const __label = (t) => %s;" s.TsLabel
          sprintf "for (const [name, text] of %s) {" docs
          "  const r = decodeNode(text);"
          sprintf
              "  console.log('visit ' + name + '\\t' + (r.ok ? %s$.fold((acc, t) => [...acc, __label(t)], [], %s).join(',') : 'DECODE'));"
              s.Union
              s.TsRoot
          "}" ]
        |> String.concat "\n"

    let private visits (lines: string list) =
        lines
        |> List.filter (fun l -> l.StartsWith "visit ")
        |> List.map (fun l ->
            let i = l.IndexOf '\t'
            l.Substring(6, i - 6), l.Substring(i + 1))
        |> Map.ofList

    /// What each host's generated fold visits for every document of `s`: `None` where its runtime
    /// is not on PATH.
    let private runOf (s: Shape, docs, _) =
        let checkedIdl = checkedOf s.Idl
        let ds = [ Derivation.Fold s.Union ]

        let fs =
            let text =
                Projected.emitted (Gen.fsharpModuleDerived GenSupport.Empty ds "Probe" checkedIdl [ "K" ])

            Projected.runFsi (Projected.scriptOf "Probe" text (fsHarness s docs))
            |> Option.map (fun (code, out, err) ->
                if code <> 0 then
                    failtestf "%s: the generated F# module compiles and runs: %s" s.Name err

                visits (out.Replace("\r\n", "\n").Split('\n') |> List.ofArray))

        let ts =
            let text = Projected.emitted (Gen.typescriptModuleDerived ds checkedIdl [ "K" ])

            runTsModule text (tsHarness s docs) |> Option.map visits

        fs, ts

    let runs =
        lazy
            (documents.Force()
             |> List.map (fun ((s: Shape, _, _) as d) -> s.Name, runOf d)
             |> Map.ofList)

    /// Each host's visit of the document `name` of the vocabulary `shape`, beside the one its bytes give.
    let check (shape: string) (name: string) =
        let _, docs, _ = documents.Force() |> List.find (fun (s, _, _) -> s.Name = shape)
        let _, _, expected = docs |> List.find (fun (n, _, _) -> n = name)
        let fs, ts = runs.Force()[shape]

        for host, got in [ "F#", fs; "TypeScript", ts ] do
            match got with
            | None -> skiptestf "%s is not on PATH - the generated fold's run is skipped" host
            | Some m -> Expect.equal (Map.tryFind name m) (Some expected) (sprintf "%s, %s: %s" host shape name)

[<Tests>]
let documentOrderTests =
    testList
        "Revision 881 — a generated fold visits every value where its bytes start"
        [ testCase "the probe shape visits A1, A2, B3, B5 on both hosts" (fun _ ->
              DocumentOrder.check "probe" "premise")

          testCase "Chain through LinkBox visits each link where its case's key is written" (fun _ ->
              DocumentOrder.check "chain" "links")

          testCase "a holder laying two presence-keyed unions visits its members in key order" (fun _ ->
              DocumentOrder.check "twoInline" "beside")

          testCase "under Declared a presence-keyed case's members are visited in its roster's order" (fun _ ->
              DocumentOrder.check "roster" "roster order")

          testCase "a tagged case and a record visit their members in key order, not declaration order" (fun _ ->
              DocumentOrder.check "tagged" "pair"
              DocumentOrder.check "tagged" "box")

          // The shape an entry that ignores the encoder's default test gets wrong: at its default `aa`
          // writes no key, so `B2` starts at `kb`, after `b`'s `B1` (A0, B1, B2); away from it, at `aa`.
          testCase "the A0, B2, B1 shape: a member omitted at its default does not enter its value" (fun _ ->
              DocumentOrder.check "omitted" "at its default"
              DocumentOrder.check "omitted" "away from its default")

          testCase "drawn, seed 881, 40 draws per vocabulary: each host's visit is the byte order" (fun _ ->
              let documents = DocumentOrder.documents.Force()

              for s, docs, _ in documents do
                  for name, _, _ in docs do
                      DocumentOrder.check s.Name name

              let drawn =
                  documents
                  |> List.sumBy (fun (s, _, _) -> if DocumentOrder.isDrawn s then DocumentOrder.draws else 0)

              let beside = documents |> List.sumBy (fun (_, _, b) -> b)
              Expect.equal drawn 280 "seven vocabularies drawn"
              Expect.isGreaterThan beside (drawn / 10) "a tenth of the draws lay a union beside another holding member"

              // The early vocabulary's `B` writes `aa` away from its default and omits it at it: both are drawn.
              let _, early, _ = documents |> List.find (fun (s, _, _) -> s.Name = "early")

              let count (key: string) =
                  early |> List.sumBy (fun (_, t, _) -> t.Split("\"" + key + "\":").Length - 1)

              Expect.isGreaterThan (count "aa") 0 "aa away from its default"
              Expect.isGreaterThan (count "kb") (count "aa") "aa at its default") ]
