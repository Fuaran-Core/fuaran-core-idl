module Fuaran.Core.Tests.IdlRecordFSharpTests

// ---------------------------------------------------------------------------
// Revision 732 — the F# backend emits a parameterised record.
//
// This file holds the F# backend to the interpreter over a parameterised record: what each entry
// emits for one (a generic record, its encoder and decoders taking one codec per parameter as a
// generic union's do, an inline one's members laid on its holder at the holder's argument), the
// refusals that stay, and the vocabulary-wide predicates the emitted module depends on.
// ---------------------------------------------------------------------------

open Expecto
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types

let private f (name: string) (t: IdlType) (opt: Optionality) : IdlField =
    { Name = name
      Type = t
      Opt = opt
      Aliases = []
      Keyed = false
      Presence = None
      Annotations = Annotations.Empty }

let private kind (tag: string) (fields: IdlField list) : IdlKind =
    { Tag = tag
      Category = "probe"
      Fields = fields
      Annotations = Annotations.Empty }

let private vocabulary (kinds: IdlKind list) : Idl =
    { Kinds = kinds
      Unions = []
      Enums = []
      Records = []
      Defaults = []
      NodeFields = []
      Ops = []
      Wire = WireShape.Default
      Harden = HardenPolicy.Undeclared
      Contracts = [] }

let private emitted (r: Result<string, CodegenError>) : string =
    match r with
    | Ok src -> src
    | Error e -> failtestf "the generator refused: %s" (CodegenError.describe e)

// ---------------------------------------------------------------------------
// The vocabulary-wide predicates: whether the vocabulary declares a hosted slot (its helpers are
// emitted only then) and which declarations carry the message parameter. Each descended a list and
// a map and no tuple, set or keyed map, so a hosted slot or a message-carrying member held only
// inside one of those emitted a module naming a helper it did not define, or a type parameter its
// declaration did not bind.
// ---------------------------------------------------------------------------

let private hosted: IdlType =
    THosted
        { FSharp = "System.Guid"
          Encode = "(fun (g: System.Guid) -> JStr(g.ToString()))"
          Decode = "(fun (j: JVal) -> match j with JStr s -> Ok(System.Guid.Parse s) | _ -> Error \"guid\")"
          Wire = Some TStr
          Format = Some HostedFormat.Uuid
          Refusal = HostedRefusal.Sentence }

let private handler: IdlType =
    TFn
        { FSharp = "unit -> 'Msg"
          TypeScript = "() => unknown"
          Placeholder = "(fun () -> Unchecked.defaultof<_>)" }

/// Every position a type can hold another in, beside the list and the map the predicates always
/// descended: what it is, the type holding `inner` there, and whether the declaration check admits
/// a hosted slot or a function there (a set's element and a keyed map's key must be orderable). A
/// generic record's and a generic union's argument are positions too ([[carriers]]).
let private holdings (inner: IdlType) : (string * IdlType * bool) list =
    [ "a tuple's component", TTuple [ inner; TInt ], true
      "a keyed map's value", TKeyedMap(TInt, inner), true
      "a set's element", TSet inner, false
      "a keyed map's key", TKeyedMap(inner, TInt), false
      "a generic record's argument", TRecord("Lab", [ inner ]), true
      "a generic union's argument", TUnion("Pick", [ inner ]), true ]

/// `vocabulary kinds` with the two generic declarations [[holdings]] applies, each holding its
/// parameter in a member.
let private carriers (kinds: IdlKind list) : Idl =
    { vocabulary kinds with
        Records =
            [ { Name = "Lab"
                Params = [ "T" ]
                Fields = [ f "label" TStr Required; f "value" (TVar "T") Required ]
                Annotations = Annotations.Empty
                Inline = false } ]
        Unions =
            [ { Name = "Pick"
                Params = [ "T" ]
                Cases =
                  [ { Tag = "One"
                      Fields = [ f "v" (TVar "T") Required ]
                      Annotations = Annotations.Empty
                      Hosted = None } ]
                Annotations = Annotations.Empty
                TagRule = UnionTagRule.CaseName
                Discrimination = UnionDiscrimination.Tagged } ] }

[<Tests>]
let predicateTests =
    testList
        "Revision 732 — the vocabulary-wide predicates descend every type"
        [ testCase
              "a hosted slot held in a tuple, a keyed map's value or a generic's argument has its helpers emitted"
              (fun _ ->
                  for where, t, admitted in holdings hosted do
                      let idl = carriers [ kind "K" [ f "held" t Required ] ]

                      Expect.equal
                          (List.isEmpty (Declare.errors idl))
                          admitted
                          (sprintf "%s: whether the declaration check admits it" where)

                      // Revision 877 — a position the check refuses reaches no entry.
                      if admitted then
                          let src = emitted (Gen.fsharpModule "Probe" (checkedOf idl) [ "K" ])

                          Expect.stringContains
                              src
                              "dHosted "
                              (sprintf "%s: the decoder reads the slot through dHosted" where)

                          Expect.stringContains
                              src
                              "let private dHosted "
                              (sprintf "%s: and the module defines it" where)

                          Expect.stringContains
                              src
                              "let private dFormat "
                              (sprintf "%s: and the format check the slot declares" where))

          testCase
              "a function over the message held in a tuple, a keyed map's value or a generic's argument makes its holder generic"
              (fun _ ->
                  for where, t, admitted in holdings handler do
                      // `Plain` holds a node (a keyed map's value may be one), so it is generic when `K` is.
                      let idl =
                          carriers
                              [ kind "K" [ f "held" t Required ]
                                kind "Plain" [ f "children" (TKeyedMap(TInt, TNode)) Required ] ]

                      Expect.equal
                          (List.isEmpty (Declare.errors idl))
                          admitted
                          (sprintf "%s: whether the declaration check admits it" where)

                      // Revision 877 — a position the check refuses reaches no entry.
                      if admitted then
                          let src = emitted (Gen.fsharpModule "Probe" (checkedOf idl) [ "K"; "Plain" ])

                          Expect.stringContains
                              src
                              "KSpec<'Msg> ="
                              (sprintf "%s: the holder binds the parameter" where)

                          Expect.stringContains src "Node<'Msg> =" (sprintf "%s: and so does the node" where)

                          Expect.stringContains
                              src
                              "PlainSpec<'Msg> ="
                              (sprintf "%s: and a kind holding a node as a keyed map's value" where)) ]

// ---------------------------------------------------------------------------
// The committed generated module over the fixture vocabulary ([[ParameterisedRecordsIdl]]): compiled
// by this project, held to the generator, and held to the interpreter's bytes in both directions.
// ---------------------------------------------------------------------------

module G = Fuaran.Core.Tests.ParameterisedRecordsGenerated

[<Tests>]
let generatedTests =
    testList
        "Revision 732 — the generated F# module over the parameterised records"
        [ testCase
              "the committed ParameterisedRecordsGenerated.fs is what the generator emits (byte for byte)"
              (fun _ ->
                  let generated = emitted (ParameterisedRecordsIdl.generate ())
                  let path = Snapshots.repoFile ParameterisedRecordsIdl.generatedFile

                  Approval.write Approval.Regen Approval.Regenerated.ParameterisedRecords path generated
                  |> ignore

                  Expect.equal
                      generated
                      (System.IO.File.ReadAllText path)
                      "regenerate with: FUARAN_REGEN=ParameterisedRecordsGenerated, running IdlRecordFSharpTests")

          testCase "the generated module reads each pinned document and re-writes its bytes" (fun _ ->
              for what, _, bytes in ParameterisedRecordsIdl.documents do
                  match G.decodeNode bytes with
                  | Ok node -> Expect.equal (G.encodeNode node) bytes (what + ": re-written unchanged")
                  | Error e ->
                      failtestf "%s: the generated decoder refused: %s" what (Fuaran.Core.DecodeError.render e)) ]

[<Tests>]
let flatGeneratedTests =
    testList
        "Revision 732 — the generated F# module in the second wire configuration"
        [ testCase
              "the committed ParameterisedRecordsFlatGenerated.fs is what the generator emits (byte for byte)"
              (fun _ ->
                  let generated = emitted (ParameterisedRecordsIdl.generateFlat ())
                  let path = Snapshots.repoFile ParameterisedRecordsIdl.flatGeneratedFile

                  Approval.write Approval.Regen Approval.Regenerated.ParameterisedRecordsFlat path generated
                  |> ignore

                  Expect.equal
                      generated
                      (System.IO.File.ReadAllText path)
                      "regenerate with: FUARAN_REGEN=ParameterisedRecordsFlatGenerated, running IdlRecordFSharpTests") ]

// ---------------------------------------------------------------------------
// The derived members and the codec-only module ([[ParameterisedRecordsIdl.derived]]): each
// committed module is held to the generator, and what it derives over a parameterised record is
// held to the value.
// ---------------------------------------------------------------------------

module D = Fuaran.Core.Tests.ParameterisedRecordsDerivedGenerated
module C = Fuaran.Core.Tests.ParameterisedRecordsCodecGenerated

let private parsed (s: string) : Fuaran.Core.JVal =
    match Fuaran.Core.Decoder.parse Fuaran.Core.ReadOptions.strict s with
    | Ok j -> j
    | Error e -> failtestf "not JSON: %s (%s)" s (Fuaran.Core.DecodeError.render e)

let private written (j: Fuaran.Core.JVal) : string =
    Fuaran.Core.Canonical.write Fuaran.Core.Rendering.CrossHost j

let private derivedNode (doc: string) : D.Node<obj> =
    match D.decodeNode doc with
    | Ok n -> n
    | Error e -> failtestf "the derived module refused %s: %s" doc (Fuaran.Core.DecodeError.render e)

let private driftGuard (stem: string) (file: string) (generated: Result<string, CodegenError>) =
    let text = emitted generated
    let path = Snapshots.repoFile file
    Approval.write Approval.Regen stem path text |> ignore

    Expect.equal
        text
        (System.IO.File.ReadAllText path)
        (sprintf "regenerate with: FUARAN_REGEN=%s, running IdlRecordFSharpTests" stem)

let private aFloat (j: Fuaran.Core.JVal) : Result<float, Fuaran.Core.DecodeError> =
    match j with
    | Fuaran.Core.JFloat f -> Ok f
    | Fuaran.Core.JInt i -> Ok(float i)
    | other -> Error(Fuaran.Core.Decoder.wrongKind "number" other)

/// The bytes pinned for the first document of the vocabulary (the `Slider`).
let private sliderBytes: string =
    match ParameterisedRecordsIdl.documents with
    | (_, _, bytes) :: _ -> bytes
    | [] -> failwith "the fixture pins no document"

[<Tests>]
let derivedTests =
    testList
        "Revision 732 — the derived members and the codec-only module over a parameterised record"
        [ testCase
              "the committed ParameterisedRecordsDerivedGenerated.fs is what the generator emits (byte for byte)"
              (fun _ ->
                  driftGuard
                      Approval.Regenerated.ParameterisedRecordsDerived
                      ParameterisedRecordsIdl.derivedGeneratedFile
                      (ParameterisedRecordsIdl.generateDerived ()))

          testCase
              "the committed ParameterisedRecordsCodecGenerated.fs is what the generator emits (byte for byte)"
              (fun _ ->
                  driftGuard
                      Approval.Regenerated.ParameterisedRecordsCodec
                      ParameterisedRecordsIdl.codecGeneratedFile
                      (ParameterisedRecordsIdl.generateCodec ()))

          testCase
              "the derived vocabulary is well-formed, and both hosts read and re-write its documents alike"
              (fun _ ->
                  let idl = ParameterisedRecordsIdl.derived
                  Expect.isEmpty (Declare.errors idl) "well-formed"

                  let documents =
                      (ParameterisedRecordsIdl.documents |> List.map (fun (_, _, bytes) -> bytes))
                      @ ParameterisedRecordsIdl.derivedCorpus

                  Expect.equal
                      (List.length documents)
                      6
                      "the three pinned documents and the three of the further kinds"

                  for doc in documents do
                      match Decode.decode idl doc with
                      | Error m -> failtestf "the interpreter refused %s: %s" doc m
                      | Ok v -> Expect.equal (Encode.encode idl v) (Ok doc) "the interpreter re-writes it"

                      Expect.equal (D.encodeNode (derivedNode doc)) doc "the derived module re-writes it"

                      match D.decodeNodeAll doc with
                      | Ok n -> Expect.equal (D.encodeNode n) doc "and so does its collecting decoder"
                      | Error es -> failtestf "the collecting decoder refused %s: %A" doc es)

          testCase
              "a fold reads a record at the instantiation: a union held at a record's argument is visited"
              (fun _ ->
                  let tree =
                      match (derivedNode ParameterisedRecordsIdl.derivedCorpus[0]).Kind with
                      | D.NodeKind.Outline s -> s.Tree
                      | other -> failtestf "an Outline expected: %A" other

                  // `Tree.n` is the derived projection: a leaf's number, none for a branch.
                  let leaves =
                      D.Tree.fold
                          (fun acc t ->
                              match D.Tree.n t with
                              | Some n -> acc @ [ n ]
                              | None -> acc)
                          []
                          tree

                  // Behind `Kid<Tree>.child` (twice, nested) and behind `Tagged<Tree>.items`.
                  Expect.equal leaves [ 1; 2; 3 ] "every nested leaf, in preorder"
                  Expect.equal (D.Tree.fold (fun n _ -> n + 1) 0 tree) 5 "the value and every nested value")

          testCase "a projection, a slot enumerator and a default record are derived over a generic record" (fun _ ->
              let range: D.Ranged<int> = { Low = 1; High = 3; Steps = None }
              Expect.equal (D.Binding.range (D.Binding.Bounded range)) (Some range) "a case's generic record member"
              Expect.equal (D.Binding.range (D.Binding.Static 1)) None "and none where the case carries none"

              let local: D.LocalState<float> = { Initial = 2.5; StateKey = "k" }
              Expect.equal (D.Binding.payload (D.Binding.Local local)) (Some local) "an inline generic record member"

              Expect.equal
                  (D.slotsOfRanged (derivedNode sliderBytes) |> List.map fst)
                  [ "range" ]
                  "the slot of a generic record, by wire field name"

              let empty: D.Tagged<int> = D.defaultTagged
              Expect.equal empty { Tag = ""; Items = []; Note = None } "a generic record's default, at any argument"

              // A declared default that is a generic record's literal is restored and omitted.
              match (derivedNode ParameterisedRecordsIdl.derivedCorpus[1]).Kind with
              | D.NodeKind.Outline s -> Expect.equal s.Trail D.defaultTagged "restored where the document omits it"
              | other -> failtestf "an Outline expected: %A" other)

          testCase "the keyed walk and the message map rebuild a generic record holding a node" (fun _ ->
              let frame = derivedNode ParameterisedRecordsIdl.derivedCorpus[2]
              Expect.equal (D.keyedChildren frame |> List.map _.Id) [ "b" ] "the node inside `Panel<string>`"
              Expect.equal (D.children frame |> List.map _.Id) [ "r" ] "beside the kind's structural child"

              let renamed =
                  D.withKeyedChildren (D.keyedChildren frame |> List.map (fun n -> { n with Id = "z" })) frame

              Expect.equal (D.keyedChildren renamed |> List.map _.Id) [ "z" ] "re-assigned through the record"

              let mapped: D.Node<int> = D.mapMsg (fun (_: obj) -> 7) frame
              Expect.equal (D.keyedChildren mapped |> List.map _.Id) [ "b" ] "the message map keeps the record's node"

              match mapped.Kind with
              | D.NodeKind.Frame s ->
                  Expect.equal s.Panel.Meta "m" "and the member held at the record's parameter"
                  Expect.equal (s.OnOpen "x") 7 "and maps the handler"
              | other -> failtestf "a Frame expected: %A" other)

          testCase
              "the codec-only module writes and reads a generic record, an inline one included, strictly too"
              (fun _ ->
                  // What the interpreter writes for `Slider.range` and `Slider.binding` in the pinned document.
                  let range = """{"high":9.5,"low":0.5,"steps":[1.5,2.5]}"""
                  let local = """{"$type":"Local","initial":2.5,"stateKey":"k"}"""
                  Expect.stringContains sliderBytes ("\"range\":" + range) "the interpreter's bytes for the record"

                  Expect.stringContains
                      sliderBytes
                      ("\"binding\":" + local)
                      "and for the case holding the inline record"

                  match C.decodeRanged aFloat (parsed range) with
                  | Error e -> failtestf "refused: %s" (Fuaran.Core.DecodeError.render e)
                  | Ok v ->
                      Expect.equal
                          v
                          { Low = 0.5
                            High = 9.5
                            Steps = Some [ 1.5; 2.5 ] }
                          "read at the argument's decoder"

                      Expect.equal
                          (written (C.encodeRanged Fuaran.Core.JFloat v))
                          range
                          "and written back to the bytes"

                  match C.decodeBinding aFloat (parsed local) with
                  | Error e -> failtestf "refused: %s" (Fuaran.Core.DecodeError.render e)
                  | Ok v ->
                      Expect.equal v (D.Binding.Local { Initial = 2.5; StateKey = "k" }) "the inline record's members"
                      Expect.equal (written (C.encodeBinding Fuaran.Core.JFloat v)) local "written beside the tag"

                  Expect.isOk
                      (C.decodeRangedStrict aFloat (parsed range))
                      "the strict reading admits the declared members"

                  for extra in
                      [ """{"high":9.5,"low":0.5,"other":1}"""
                        """{"$type":"Bounded","range":{"high":1,"low":0,"other":1}}"""
                        """{"$type":"Local","initial":2.5,"stateKey":"k","other":1}""" ] do
                      let answer =
                          if extra.Contains "$type" then
                              C.decodeBindingStrict aFloat (parsed extra) |> Result.map ignore
                          else
                              C.decodeRangedStrict aFloat (parsed extra) |> Result.map ignore

                      match answer with
                      | Ok() -> failtestf "the strict reading admitted %s" extra
                      | Error e ->
                          Expect.equal
                              e.Code
                              Fuaran.Core.DecodeCode.UndeclaredMember
                              (extra + ": an undeclared member")) ]

// ---------------------------------------------------------------------------
// The value printers, and the refusals the F# backend keeps over a parameterised record. Each kept
// refusal is one a generic union already meets in the same words, or the declaration's own: none
// is the refusal of an entry that does not emit a parameterised record.
// ---------------------------------------------------------------------------

let private record (name: string) (pars: string list) (fields: IdlField list) : IdlRecord =
    { Name = name
      Params = pars
      Fields = fields
      Annotations = Annotations.Empty
      Inline = false }

let private union (name: string) (pars: string list) (cases: (string * IdlField list) list) : IdlUnion =
    { Name = name
      Params = pars
      Cases =
        cases
        |> List.map (fun (tag, fields) ->
            { Tag = tag
              Fields = fields
              Annotations = Annotations.Empty
              Hosted = None })
      Annotations = Annotations.Empty
      TagRule = UnionTagRule.CaseName
      Discrimination = UnionDiscrimination.Tagged }

let private refusal (r: Result<string, CodegenError>) : string =
    match r with
    | Ok _ -> failtest "the generator emitted where a refusal was expected"
    | Error e -> CodegenError.describe e

[<Tests>]
let printerAndRefusalTests =
    testList
        "Revision 732 — the value printers and the kept refusals over a parameterised record"
        [ testCase "an authored value of a parameterised record prints each member at its argument" (fun _ ->
              let idl = ParameterisedRecordsIdl.idl

              // `value` is the record's parameter: an enum at one reference, a record at another.
              Expect.equal
                  (Gen.fsharpValue
                      (checkedOf idl)
                      (TRecord("Entry", [ TStr; TEnum "Direction" ]))
                      (VRecord [ "key", VStr "name"; "value", VEnum "desc" ]))
                  (Ok "(Ok({ Key = \"name\"; Value = Some(Direction.desc) }) : Result<_, Fuaran.Core.DecodeError>)")
                  "an enum's host case at the parameter"

              Expect.equal
                  (Gen.fsharpValue
                      (checkedOf idl)
                      (TRecord("Labelled", [ TRecord("Ranged", [ TInt ]) ]))
                      (VRecord [ "label", VStr "w"; "value", VRecord [ "low", VInt 2; "high", VInt 4 ] ]))
                  (Ok
                      "(Ok({ Label = \"w\"; Value = { Low = 2; High = 4; Steps = None } }) : Result<_, Fuaran.Core.DecodeError>)")
                  "a record applied to a record"

              // The value does not fit the argument: refused, not printed at the declared variable.
              Expect.isError
                  (Gen.fsharpValue
                      (checkedOf idl)
                      (TRecord("Labelled", [ TInt ]))
                      (VRecord [ "label", VStr "w"; "value", VStr "x" ]))
                  "a string where the argument is an integer")

          testCase "a declared default that is a parameterised record's literal is printed at its argument" (fun _ ->
              let src = emitted (ParameterisedRecordsIdl.generateDerived ())

              Expect.stringContains
                  src
                  "(match s.Trail with | { Tag = \"\"; Items = []; Note = None } -> None | _ -> Some(\"trail\", (encTagged JStr) s.Trail))"
                  "the encoder omits the member at the literal, tested by a match"

              Expect.stringContains
                  src
                  "dDef \"trail\" __fs (decTagged dStr) ({ Tag = \"\"; Items = []; Note = None })"
                  "and the decoder restores it"

              // A member of the literal held AT the parameter is printed at the argument: read as
              // declared it is a value at a type variable, which no literal spells.
              let atParameter =
                  { vocabulary
                        [ kind
                              "K"
                              [ f
                                    "pin"
                                    (TRecord("Pinned", [ TInt ]))
                                    (OmitDefault(VRecord [ "label", VStr "a"; "value", VInt 3 ])) ] ] with
                      Records = [ record "Pinned" [ "T" ] [ f "label" TStr Required; f "value" (TVar "T") Required ] ] }

              Expect.isEmpty (Declare.errors atParameter) "the declaration is admitted"

              Expect.stringContains
                  (emitted (Gen.fsharpModule "Probe" (checkedOf atParameter) [ "K" ]))
                  "(match s.Pin with | { Label = \"a\"; Value = 3 } -> None | _ -> Some(\"pin\", (encPinned JInt) s.Pin))"
                  "the member at the parameter is an integer literal")

          testCase "an omit-at-default member at a type parameter is refused, for a union and a record alike" (fun _ ->
              // The default's type is the parameter's, known only at an instantiation, and the generic
              // encoder is one function for every instantiation: F# has no literal to test against.
              let holder =
                  kind
                      "K"
                      [ f "u" (TUnion("U", [ TInt ])) Required
                        f "r" (TRecord("R", [ TInt ])) Required ]

              let member' = f "at" (TVar "T") (OmitDefault(VInt 0))

              let asUnion =
                  { vocabulary [ holder ] with
                      Unions = [ union "U" [ "T" ] [ "Only", [ member' ] ] ]
                      Records = [ record "R" [ "T" ] [ f "plain" (TVar "T") Required ] ] }

              let asRecord =
                  { vocabulary [ holder ] with
                      Unions = [ union "U" [ "T" ] [ "Only", [ f "plain" (TVar "T") Required ] ] ]
                      Records = [ record "R" [ "T" ] [ member' ] ] }

              for what, idl in [ "a union case's member", asUnion; "a record's member", asRecord ] do
                  Expect.isEmpty (Declare.errors idl) (what + ": the declaration is admitted")

                  Expect.equal
                      (Gen.fsharpModule "Probe" (checkedOf idl) [ "K" ])
                      (Error(CodegenError.UnsupportedDefault(TVar "T", VInt 0)))
                      (what + ": refused as a default no literal spells"))

          testCase
              "a node held through a generic record's argument is refused by the keyed walk, as a union's is"
              (fun _ ->
                  let idl =
                      { vocabulary
                            [ kind "K" [ f "boxed" (TRecord("Box", [ TNode ])) Required ]
                              kind "Leaf" [ f "n" TInt Required ] ] with
                          Records = [ record "Box" [ "T" ] [ f "held" (TVar "T") Required ] ] }

                  // The structural module emits the record; only the per-declaration walk refuses.
                  Expect.isOk
                      (Gen.fsharpModule "Probe" (checkedOf idl) [ "K"; "Leaf" ])
                      "the codec reads the node through the argument"

                  Expect.stringContains
                      (refusal (
                          Gen.fsharpModuleDerived
                              GenSupport.Empty
                              [ Derivation.KeyedPositions ]
                              "Probe"
                              (checkedOf idl)
                              [ "K"; "Leaf" ]
                      ))
                      "a node held through a type argument of the generic record 'Box'"
                      "by the record's name"

                  let asUnion =
                      { idl with
                          Records = []
                          Unions = [ union "Box" [ "T" ] [ "Only", [ f "held" (TVar "T") Required ] ] ]
                          Kinds =
                              [ kind "K" [ f "boxed" (TUnion("Box", [ TNode ])) Required ]
                                kind "Leaf" [ f "n" TInt Required ] ] }

                  Expect.stringContains
                      (refusal (
                          Gen.fsharpModuleDerived
                              GenSupport.Empty
                              [ Derivation.KeyedPositions ]
                              "Probe"
                              (checkedOf asUnion)
                              [ "K"; "Leaf" ]
                      ))
                      "a node held through a type argument of the generic union 'Box'"
                      "the union's sentence, word for word but the one")

          testCase
              "the message parameter carried through a generic record's argument is refused by the message map"
              (fun _ ->
                  let handler: IdlType =
                      TFn
                          { FSharp = "string -> 'Msg"
                            TypeScript = "(x: string) => Msg"
                            Placeholder = "(fun (_: string) -> box \"<closure>\")" }

                  let idl =
                      { vocabulary [ kind "K" [ f "boxed" (TRecord("Box", [ handler ])) Required ] ] with
                          Records = [ record "Box" [ "T" ] [ f "held" (TVar "T") Required ] ] }

                  let src = emitted (Gen.fsharpModule "Probe" (checkedOf idl) [ "K" ])

                  Expect.stringContains
                      src
                      "KSpec<'Msg> ="
                      "the holder is generic in the message, through the argument"

                  Expect.stringContains src "Box<'T> =" "and the record is generic in its own parameter alone"

                  Expect.stringContains
                      (refusal (
                          Gen.fsharpModuleDerived
                              GenSupport.Empty
                              [ Derivation.MapMsg ]
                              "Probe"
                              (checkedOf idl)
                              [ "K" ]
                      ))
                      "the message map through a type argument of 'Box' at K.boxed"
                      "by the record's name and the member")

          testCase "a fold through a record whose recursion grows its type argument is refused by name" (fun _ ->
              // `Grow<T>` names `Grow<T list>` at every step: the fold has no last instantiation to read.
              let idl =
                  { vocabulary [ kind "K" [ f "tree" (TUnion("Tree", [])) Required ] ] with
                      Unions =
                          [ union
                                "Tree"
                                []
                                [ "Leaf", []
                                  "Branch", [ f "grown" (TRecord("Grow", [ TUnion("Tree", []) ])) Required ] ] ]
                      Records =
                          [ record
                                "Grow"
                                [ "T" ]
                                [ f "here" (TVar "T") Required
                                  f "next" (TRecord("Grow", [ TList(TVar "T") ])) Optional ] ] }

              Expect.isOk
                  (Gen.fsharpModule "Probe" (checkedOf idl) [ "K" ])
                  "the codec emits the growing record (F# recurses polymorphically)"

              Expect.stringContains
                  (refusal (
                      Gen.fsharpModuleDerived
                          GenSupport.Empty
                          [ Derivation.Fold "Tree" ]
                          "Probe"
                          (checkedOf idl)
                          [ "K" ]
                  ))
                  "a fold over 'Tree' through the generic record 'Grow', which has no finite set of instantiations: Grow<'T> reaches Grow<list<'T>>"
                  "by the union's and the record's names")

          testCase
              "a record holding a host-only function takes wire equality only where it declares no parameter"
              (fun _ ->
                  let hostOnly: IdlType =
                      TFn
                          { FSharp = "string -> unit"
                            TypeScript = "(x: string) => void"
                            Placeholder = "ignore" }

                  let idl (pars: string list) =
                      { vocabulary
                            [ kind "K" [ f "plain" (TRecord("Plain", pars |> List.map (fun _ -> TInt))) Required ] ] with
                          Records = [ record "Plain" pars [ f "n" TInt Required; f "onTick" hostOnly HostOnly ] ] }

                  let plain = emitted (Gen.fsharpModule "Probe" (checkedOf (idl [])) [ "K" ])

                  Expect.stringContains
                      plain
                      "[<CustomEquality; NoComparison>]\ntype Plain ="
                      "the record compares its wire members"

                  let generic = emitted (Gen.fsharpModule "Probe" (checkedOf (idl [ "T" ])) [ "K" ])
                  Expect.stringContains generic "type Plain<'T> =" "the generic record is declared"
                  Expect.isFalse (generic.Contains "CustomEquality") "and takes no custom equality") ]

// ---------------------------------------------------------------------------
// A generic record's literal as a declared default, where the member's type applies the record to
// its holder's parameter ([[ParameterisedRecordsIdl.defaulted]]). The encoder of such a holder is
// generic, so the test "is this value the default" cannot be `=` (F# asks `'T: equality` of it, and
// the module does not compile); it is a match on the literal, which asks nothing of the argument.
// The committed module is compiled by this project, which is the assertion that it compiles.
// ---------------------------------------------------------------------------

module Dflt = Fuaran.Core.Tests.ParameterisedRecordsDefaultsGenerated

[<Tests>]
let defaultedTests =
    testList
        "Revision 732 — a generic record's literal as the default of a member typed at its holder's parameter"
        [ testCase
              "the committed ParameterisedRecordsDefaultsGenerated.fs is what the generator emits (byte for byte)"
              (fun _ ->
                  driftGuard
                      Approval.Regenerated.ParameterisedRecordsDefaults
                      ParameterisedRecordsIdl.defaultedGeneratedFile
                      (ParameterisedRecordsIdl.generateDefaulted ()))

          testCase
              "each holder's test of the default is a match on the literal, and none asks equality of a record"
              (fun _ ->
                  let text = emitted (ParameterisedRecordsIdl.generateDefaulted ())

                  // The declaration that opens with `head`, to the line before the next one.
                  let declarationOf (head: string) =
                      match
                          text.Split('\n')
                          |> Array.skipWhile (fun l -> not (l.Contains head))
                          |> List.ofArray
                      with
                      | [] -> failtestf "the module declares no '%s'" head
                      | first :: rest ->
                          first
                          :: (rest
                              |> List.takeWhile (fun l -> not (l.StartsWith "and " || l.StartsWith "let ")))
                          |> String.concat "\n"

                  let test (src: string) =
                      sprintf "(match %s with | { Tag = \"\"; Items = [] } -> None | _ -> Some(" src

                  for what, head, src in
                      [ "a generic record", "encOuter<'T>", "s.Inner"
                        "a generic union's case", "| Pick.Held (inner, x) ->", "inner"
                        "an inline generic record", "encMembersLaid<'T>", "s.Inner"
                        "a closed argument that carries no equality", "Canonical.typed \"Defaults\"", "s.Format" ] do
                      Expect.stringContains (declarationOf head) (test src) what

                  Expect.isFalse
                      (text.Contains "= { Tag = \"\"; Items = [] } then")
                      "no encoder compares a record's literal with `=`")

          testCase "a record that declares no parameter keeps its `=` test, so its module does not move" (fun _ ->
              let plain =
                  { vocabulary
                        [ kind
                              "K"
                              [ f "p" (TRecord("Plain", [])) (OmitDefault(VRecord [ "tag", VStr ""; "n", VInt 0 ]))
                                f "x" TInt Required ] ] with
                      Records =
                          [ { Name = "Plain"
                              Params = []
                              Fields = [ f "tag" TStr Required; f "n" TInt Required ]
                              Annotations = Annotations.Empty
                              Inline = false } ] }

              let text = emitted (Gen.fsharpModule "Probe" (checkedOf plain) [ "K" ])
              Expect.stringContains text "(if s.P = { Tag = \"\"; N = 0 } then None else " "tested by `=`, as before"
              Expect.isFalse (text.Contains "match s.P with") "not by a match")

          testCase
              "the vocabulary is well-formed, and the interpreter and the compiled module re-write each document alike"
              (fun _ ->
                  let idl = ParameterisedRecordsIdl.defaulted
                  Expect.isEmpty (Declare.errors idl) "well-formed"

                  Expect.equal
                      (List.length ParameterisedRecordsIdl.defaultedDocuments)
                      4
                      "every default left out under two cases, and each literal away from it"

                  for what, doc in ParameterisedRecordsIdl.defaultedDocuments do
                      Expect.equal
                          (Decode.decode idl doc |> Result.bind (Encode.encode idl))
                          (Ok doc)
                          (what + ": the interpreter")

                      match Dflt.decodeNode doc with
                      | Ok node -> Expect.equal (Dflt.encodeNode node) doc (what + ": the compiled module")
                      | Error e ->
                          failtestf "%s: the compiled decoder refused: %s" what (Fuaran.Core.DecodeError.render e)

                      match Dflt.decodeNodeAll doc with
                      | Ok node -> Expect.equal (Dflt.encodeNode node) doc (what + ": the collecting decoder")
                      | Error es -> failtestf "%s: the collecting decoder refused: %A" what es)

          testCase "a default written on the wire is left out by both hosts, in every holder" (fun _ ->
              let idl = ParameterisedRecordsIdl.defaulted

              Expect.equal (List.length ParameterisedRecordsIdl.defaultedWritten) 2 "both documents"

              for doc, canonical in ParameterisedRecordsIdl.defaultedWritten do
                  Expect.notEqual doc canonical "the document writes a default"

                  Expect.equal
                      (Decode.decode idl doc |> Result.bind (Encode.encode idl))
                      (Ok canonical)
                      "the interpreter leaves each default out"

                  match Dflt.decodeNode doc with
                  | Ok node -> Expect.equal (Dflt.encodeNode node) canonical "the compiled module leaves each out"
                  | Error e -> failtestf "the compiled decoder refused %s: %s" doc (Fuaran.Core.DecodeError.render e)) ]

// ---------------------------------------------------------------------------
// Revision 749 — every vocabulary the declaration check admits emits F# that compiles. Each test
// below generates a module, compiles it with `dotnet fsi` beside Core's assemblies and, where it
// matters, runs it: the printed lines are the test's reading of what the compiled module answers.
// ---------------------------------------------------------------------------

/// Compile (and run) `body` after the module `idl` generates; the lines it prints, or a failure.
let private compiled (stem: string) (idl: Idl) (body: string) : string list =
    let decls =
        emitted (Gen.fsharpModule "Probe749" (checkedOf idl) (idl.Kinds |> List.map _.Tag))
        |> fun m -> m.Replace("module Probe749\n", "")

    let dllRef (name: string) =
        "#r @\""
        + System.IO.Path.Combine(System.AppContext.BaseDirectory, name)
        + "\"\n"

    let fsx =
        [ "Fuaran.Core.Text.dll"
          "Fuaran.Core.Wire.dll"
          "Fuaran.Core.Tree.dll"
          "Fuaran.Core.Validator.dll" ]
        |> List.map dllRef
        |> String.concat ""
        |> fun refs -> refs + decls + "\n\n" + body + "\n"

    let path =
        System.IO.Path.Combine(
            System.IO.Path.GetTempPath(),
            sprintf "fuaran-749-%s-%s.fsx" stem (System.Guid.NewGuid().ToString("N"))
        )

    System.IO.File.WriteAllText(path, fsx)

    try
        match ChildProcess.run (ChildProcess.command "dotnet" ("fsi \"" + path + "\"")) with
        | Error _ -> skiptest "dotnet not on PATH — the compiled-module check is skipped"
        | Ok p when p.Exit <> 0 -> failtestf "the module for %s does not compile (fsi %d): %s" stem p.Exit p.Stderr
        | Ok p ->
            p.Stdout.Replace("\r\n", "\n").Split('\n')
            |> Array.filter (fun l -> l <> "")
            |> List.ofArray
    finally
        try
            System.IO.File.Delete path
        with _ ->
            ()

let private int64Texts: string list =
    [ "0x1F"
      "0b1"
      "0o7"
      "+5"
      " 5"
      "5 "
      "1_000"
      "\u0661\u0662\u0663"
      "31"
      "-5" ]

let private int64Doc (s: string) : string =
    // The texts hold no quote and no backslash, so each is its own JSON string body.
    sprintf """{"id":"n","kind":{"$type":"K","n":"%s"}}""" s

[<Tests>]
let plainRecordOmitTests =
    testList
        "Revision 749 — a plain record's omitted default is tested by `=` where it compares, by a match where not"
        [ // Revision 749 (D309.4) — a plain record's omitted default is tested by `=` where the record
          // compares and by a match where it does not, decided by the one analysis (`Decl.compares`).
          // Each module is compiled and run; the record that does not compare is also one level down.
          for name, sig', fields, records, literal, test in
              [ "a record that compares",
                None,
                [ f "cfg" (TRecord("Cfg", [])) (OmitDefault(VRecord [ "n", VInt 0 ])) ],
                [ record "Cfg" [] [ f "n" TInt Required ] ],
                "Cfg = { N = 0 }",
                "(if s.Cfg = { N = 0 } then None else "
                "a record holding a union that holds a message function",
                Some "int -> 'Msg",
                [ f "cfg" (TRecord("Cfg", [])) (OmitDefault(VRecord [ "act", VUnion("Idle", []) ])) ],
                [ record "Cfg" [] [ f "act" (TUnion("Act", [])) Required ] ],
                "Cfg = { Act = Act.Idle }",
                "(match s.Cfg with | { Act = Act.Idle } -> None | _ -> "
                "a record holding a union that holds a plain function",
                Some "int -> int",
                [ f "cfg" (TRecord("Cfg", [])) (OmitDefault(VRecord [ "act", VUnion("Idle", []) ])) ],
                [ record "Cfg" [] [ f "act" (TUnion("Act", [])) Required ] ],
                "Cfg = { Act = Act.Idle }",
                "(match s.Cfg with | { Act = Act.Idle } -> None | _ -> "
                "a record holding a record holding a union that holds a function",
                Some "int -> int",
                [ f
                      "outer"
                      (TRecord("Outer", []))
                      (OmitDefault(VRecord [ "cfg", VRecord [ "act", VUnion("Idle", []) ] ])) ],
                [ record "Outer" [] [ f "cfg" (TRecord("Cfg", [])) Required ]
                  record "Cfg" [] [ f "act" (TUnion("Act", [])) Required ] ],
                "Outer = { Cfg = { Act = Act.Idle } }",
                "(match s.Outer with | { Cfg = { Act = Act.Idle } } -> None | _ -> " ] ->
              testCase name (fun _ ->
                  let unions =
                      match sig' with
                      | None -> []
                      | Some s ->
                          let fnSig: ClosureSig =
                              { FSharp = s
                                TypeScript = "(n: number) => unknown"
                                Placeholder = "(fun _ -> Unchecked.defaultof<_>)" }

                          [ union "Act" [] [ "Run", [ f "go" (TFn fnSig) Required ]; "Idle", [] ] ]

                  let idl =
                      { vocabulary [ kind "K" fields ] with
                          Unions = unions
                          Records = records }

                  Expect.stringContains
                      (emitted (Gen.fsharpModule "Probe749" (checkedOf idl) [ "K" ]))
                      test
                      "the omit test"

                  let lines =
                      compiled
                          "omit-plain-record"
                          idl
                          (sprintf "printfn \"%%s\" (encodeNode { Id = \"n\"; Kind = NodeKind.K { %s } })" literal)

                  Expect.equal lines [ """{"id":"n","kind":{"$type":"K"}}""" ] "the default is left out") ]

[<Tests>]
let compiledModuleTests =
    testList
        "Revision 749 — the emitted F# compiles"
        [ testCase "the int64 reader converts with no format provider (Fable 5 flags one)" (fun _ ->
              let template =
                  use s =
                      typeof<GenSupport>.Assembly.GetManifestResourceStream "Templates/fs-wider-decode.fs.txt"

                  (new System.IO.StreamReader(s)).ReadToEnd()

              Expect.isFalse (template.Contains "Int64.Parse") "no provider-taking parse"
              Expect.stringContains template "|> Result.map int64" "the conversion is FSharp.Core's int64")

          testCase
              "an int64 text is refused or read as the interpreter does: hex, binary, octal, +, spaces, _ and non-ASCII digits refused"
              (fun _ ->
                  let idl = vocabulary [ kind "K" [ f "n" TInt64 Required ] ]

                  let interpreter (s: string) =
                      match Decode.decodeDetailed idl (int64Doc s) with
                      | Ok v -> "ok " + (Encode.encode idl v |> Result.defaultValue "?")
                      | Error e -> "refused " + Fuaran.Core.DecodeError.codeName e.Code

                  let body =
                      int64Texts
                      |> List.map (fun s ->
                          sprintf
                              "match decodeNode %s with\n| Ok n -> printfn \"ok %%s\" (encodeNode n)\n| Error e -> printfn \"refused %%s\" (DecodeError.codeName e.Code)"
                              (SourceLit.fsString (int64Doc s)))
                      |> String.concat "\n"

                  let generated = compiled "int64-texts" idl body

                  Expect.equal
                      generated
                      (int64Texts |> List.map interpreter)
                      "the compiled module answers each as the interpreter"

                  Expect.equal
                      (generated |> List.filter (fun l -> l.StartsWith "ok"))
                      [ """ok {"id":"n","kind":{"$type":"K","n":"31"}}"""
                        """ok {"id":"n","kind":{"$type":"K","n":"-5"}}""" ]
                      "only the canonical decimal texts are read") ]

// Revision 749 — unions named as FSharp.Core types, with case names FSharp.Core uses too: each with a
// value-carrying case and a nullary one, each a member omitted at a default of either case.
let private clashing: (string * string * string) list =
    [ "Choice", "Choice1Of2", "Choice2Of2"
      "Result", "Ok", "Error"
      "Option", "Some", "None"
      "Map", "Some", "Error" ]

let private clashVocabulary (generic: bool) : Idl =
    let payload = if generic then TVar "T" else TInt

    let at name =
        TUnion(name, (if generic then [ TInt ] else []))

    { vocabulary
          [ kind
                "K"
                (clashing
                 |> List.collect (fun (name, held, bare) ->
                     let low = name.ToLowerInvariant()

                     [ f (low + "1") (at name) (OmitDefault(VUnion(held, [ "v", VInt 1 ])))
                       f (low + "2") (at name) (OmitDefault(VUnion(bare, []))) ])) ] with
        Unions =
            clashing
            |> List.map (fun (name, held, bare) ->
                union name (if generic then [ "T" ] else []) [ held, [ f "v" payload Required ]; bare, [] ]) }

/// The kind's members at `held(first)` and `held(second)` (the defaults are held(1) and the bare case).
let private clashNode (generic: bool) (first: int) (second: int option) : string * IdlValue =
    let arg = if generic then "<int>" else ""

    let members =
        clashing
        |> List.map (fun (name, held, bare) ->
            let low = name.ToLowerInvariant()

            let two =
                match second with
                | Some n -> sprintf "%s%s.%s(%d)" name arg held n, VUnion(held, [ "v", VInt n ])
                | None -> sprintf "%s%s.%s" name arg bare, VUnion(bare, [])

            (sprintf "%s1 = %s%s.%s(%d)" name name arg held first, (low + "1", VUnion(held, [ "v", VInt first ]))),
            (sprintf "%s2 = %s" name (fst two), (low + "2", snd two)))

    let source =
        members |> List.collect (fun (a, b) -> [ fst a; fst b ]) |> String.concat "; "

    let value = members |> List.collect (fun (a, b) -> [ snd a; snd b ])
    sprintf "printfn \"%%s\" (encodeNode { Id = \"n\"; Kind = NodeKind.K { %s } })" source, VNode("n", "K", value)

[<Tests>]
let clashingNameTests =
    testList
        "Revision 749 — a union named as an FSharp.Core type, generic or not, compiles in both spellings of its default"
        [ for generic in [ true; false ] ->
              testCase (if generic then "generic unions" else "non-generic unions") (fun _ ->
                  let idl = clashVocabulary generic

                  let cases =
                      [ clashNode generic 1 None // every member at its default
                        clashNode generic 2 (Some 3) ] // none at its default

                  // Each document read back through the compiled decoder restores every default.
                  let roundTrip =
                      sprintf
                          "match decodeNode %s with\n| Ok n -> printfn \"%%s\" (encodeNode n)\n| Error e -> printfn \"refused %%s\" (DecodeError.render e)"
                          (SourceLit.fsString """{"id":"n","kind":{"$type":"K"}}""")

                  let lines =
                      compiled
                          (if generic then "clash-generic" else "clash-plain")
                          idl
                          (String.concat "\n" ((cases |> List.map fst) @ [ roundTrip ]))

                  let interpreter =
                      cases
                      |> List.map (fun (_, v) ->
                          match Encode.encode idl v with
                          | Ok w -> w
                          | Error m -> failtestf "interpreter: %s" m)

                  Expect.equal
                      lines
                      (interpreter @ [ """{"id":"n","kind":{"$type":"K"}}""" ])
                      "the omit test matches exactly the default, and the decoder restores it"

                  Expect.equal
                      (List.head interpreter)
                      """{"id":"n","kind":{"$type":"K"}}"""
                      "every member at its default is left out") ]

// Revision 749 — the scaffold's value printer spells a case as the default literal does, qualified.
[<Tests>]
let scaffoldValueTests =
    testList
        "Revision 749 — the scaffold value of a union named as an FSharp.Core type compiles"
        [ for generic in [ true; false ] ->
              testCase (if generic then "generic" else "not generic") (fun _ ->
                  let idl = clashVocabulary generic
                  let at = TUnion("Choice", (if generic then [ TInt ] else []))

                  let value =
                      match Gen.fsharpValue (checkedOf idl) at (VUnion("Choice1Of2", [ "v", VInt 4 ])) with
                      | Ok v -> v
                      | Error e -> failtestf "refused: %A" e

                  let lines =
                      compiled
                          (if generic then "scaffold-generic" else "scaffold-plain")
                          idl
                          (sprintf "let __v = %s\nprintfn \"%%A\" __v" value)

                  Expect.equal lines [ "Ok (Choice1Of2 4)" ] "the value compiles, and is the case it names") ]

[<Tests>]
let nodelessTests =
    testList
        "Revision 749 — a vocabulary with no kind"
        [ testCase "emits a module with no node layer, and it compiles and runs" (fun _ ->
              let idl =
                  { vocabulary [] with
                      Unions = [ union "Act" [] [ "Run", [ f "n" TInt Required ]; "Idle", [] ] ]
                      Records = [ record "Cfg" [] [ f "act" (TUnion("Act", [])) Required ] ] }

              let src = emitted (Gen.fsharpModule "Probe749" (checkedOf idl) [])
              Expect.isFalse (src.Contains "NodeKind") "no node kind"
              Expect.isFalse (src.Contains "decodeNode") "no node entry"
              Expect.equal (compiled "nodeless" idl "printfn \"compiled\"") [ "compiled" ] "the module compiles"

              Expect.stringContains
                  (emitted (Gen.fsharpTypes (checkedOf idl)))
                  "Cfg"
                  "the types alone emit, with no node")

          testCase "refuses by name a member holding a node" (fun _ ->
              let idl =
                  { vocabulary [] with
                      Records = [ record "Cfg" [] [ f "child" TNode Optional ] ] }

              // The module reaches declarations from the kinds it emits, so with none it reaches no
              // member; the type declarations take every declaration, and meet this one.
              match Gen.fsharpTypes (checkedOf idl) with
              | Ok _ -> failtest "a node held with no kind was emitted"
              | Error e ->
                  Expect.stringContains
                      (CodegenError.describe e)
                      "the member 'child', a node or node kind, in a vocabulary that declares no kind"
                      "named") ]
