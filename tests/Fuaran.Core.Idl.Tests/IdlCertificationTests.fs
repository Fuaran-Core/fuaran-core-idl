module Fuaran.Core.Tests.IdlCertificationTests

open System
open Expecto
open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Tests.ReferenceIdl
open Fuaran.Core.Idl.Codegen.Types

// ---------------------------------------------------------------------------
// Revision 114 — the engine's certification, WITHOUT a domain vocabulary.
//
// D14 said the UI vocabulary in this repo's tests is an engine-certification
// fixture, not a home, and that it may leave "once the engine's certification no
// longer rests on it". This file is what that sentence has to be measured against:
// the interpreter's byte-identity, the artifact round-trip, the regeneration triple
// and the codegen trust boundary, all certified over vocabularies no domain owns —
// the two VENDORED foreign ones (`docIdl`, `scoreIdl`, each with a corpus written
// outside this repo) and the Core-owned `refIdl` beside them.
//
// The division of labour, stated here because it is the claim and not a detail:
//
//   * `docIdl`   — a foreign corpus, a declared non-default wire shape (bare-string
//                  discriminator, flat node envelope, declaration key order), and a
//                  generated F# module that COMPILES in this project (`DocGenerated.fs`).
//   * `scoreIdl` — a second foreign corpus, records and omit-at-default at scale.
//   * `refIdl`   — the remainder of the type model neither foreign vocabulary uses:
//                  `TFn`, `THosted`, `TClosure`, `TOpaque`, `TJson`, `TMap`, `TVar`,
//                  `HostOnly`, declared annotations, a wire-mapped enum, and the op
//                  vocabulary (`TKind` / `TOp`).
//
// The coverage claim is ENFORCED below rather than asserted in this comment: a test
// walks the union of the three and fails if any `IdlType` or `Optionality` case is
// unreached. That is what makes the D14 completion criterion checkable instead of a
// judgement someone has to re-make.
// ---------------------------------------------------------------------------

/// The vocabularies the engine is certified over — no domain owns any of them.
let private neutralVocabularies =
    [ "reference", refIdl
      "second-domain", SecondDomainIdl.docIdl
      "score-domain", ScoreDomainIdl.scoreIdl
      "spike", Fuaran.Core.Tests.MiniIdl.miniIdl ]

/// The round-trip sweep runs over the certification set PLUS the value-coverage
/// vocabulary, which exists only to exercise the artifact's `IdlValue` projection and
/// is deliberately not part of the engine-coverage claim above.
let private roundTripVocabularies =
    neutralVocabularies @ [ "value-coverage", valueCoverageIdl ]

// ---------------------------------------------------------------------------
// Coverage — the D14 completion criterion, mechanised.
// ---------------------------------------------------------------------------

let rec private typeCases (t: IdlType) : string list =
    match t with
    | TStr -> [ "TStr" ]
    | TInt -> [ "TInt" ]
    | TBool -> [ "TBool" ]
    | TFloat -> [ "TFloat" ]
    | TEnum _ -> [ "TEnum" ]
    | TUnion(_, args) -> "TUnion" :: (args |> List.collect typeCases)
    | TVar _ -> [ "TVar" ]
    | TNode -> [ "TNode" ]
    | TKind -> [ "TKind" ]
    | TOp -> [ "TOp" ]
    | TList inner -> "TList" :: typeCases inner
    | TMap v -> "TMap" :: typeCases v
    | TRecord _ -> [ "TRecord" ]
    | TClosure -> [ "TClosure" ]
    | TFn _ -> [ "TFn" ]
    | TOpaque -> [ "TOpaque" ]
    | TJson -> [ "TJson" ]
    | THosted _ -> [ "THosted" ]
    | TInt64 -> [ "TInt64" ]
    | TDecimal -> [ "TDecimal" ]
    | TBytes -> [ "TBytes" ]
    | TTimeOfDay -> [ "TTimeOfDay" ]
    | TDuration -> [ "TDuration" ]
    | TTuple cs -> "TTuple" :: (cs |> List.collect typeCases)
    | TSet e -> "TSet" :: typeCases e
    | TKeyedMap(k, v) -> "TKeyedMap" :: (typeCases k @ typeCases v)

let private optCase (o: Optionality) =
    match o with
    | Required -> "Required"
    | Optional -> "Optional"
    | OmitDefault _ -> "OmitDefault"
    | HostOnly -> "HostOnly"

let private allFields (idl: Idl) : IdlField list =
    (idl.Kinds |> List.collect _.Fields)
    @ (idl.Ops |> List.collect _.Fields)
    @ (idl.Unions |> List.collect (fun u -> u.Cases |> List.collect _.Fields))
    @ (idl.Records |> List.collect _.Fields)
    @ idl.NodeFields

let private everyTypeCase =
    [ "TStr"
      "TInt"
      "TBool"
      "TFloat"
      "TEnum"
      "TUnion"
      "TVar"
      "TNode"
      "TKind"
      "TOp"
      "TList"
      "TMap"
      "TRecord"
      "TClosure"
      "TFn"
      "TOpaque"
      "TJson"
      "THosted"
      // Revision 639 — the wider data universe, reached by the reference vocabulary's `Tally`.
      "TInt64"
      "TDecimal"
      "TBytes"
      "TTimeOfDay"
      "TDuration"
      "TTuple"
      "TSet"
      "TKeyedMap" ]

[<Tests>]
let coverage =
    testList
        "Revision 114 — the engine is certified without a domain vocabulary"
        [ testCase "the neutral vocabularies between them reach every IdlType case" (fun _ ->
              let reached =
                  neutralVocabularies
                  |> List.collect (fun (_, idl) -> allFields idl |> List.collect (fun f -> typeCases f.Type))
                  |> Set.ofList

              // `TClosure` is `TFn` without a declared signature — the pre-689 spelling,
              // still admitted by the model and still encoded, so it is named here rather
              // than treated as superseded.
              let missing = everyTypeCase |> List.filter (fun c -> not (reached.Contains c))

              Expect.isEmpty
                  missing
                  (sprintf
                      "these IdlType cases are reached by NO neutral vocabulary, so the engine's certification would rest on a domain's: %A"
                      missing))

          testCase "the neutral vocabularies between them reach every Optionality case" (fun _ ->
              let reached =
                  neutralVocabularies
                  |> List.collect (fun (_, idl) -> allFields idl |> List.map (fun f -> optCase f.Opt))
                  |> Set.ofList

              let missing =
                  [ "Required"; "Optional"; "OmitDefault"; "HostOnly" ]
                  |> List.filter (fun c -> not (reached.Contains c))

              Expect.isEmpty
                  missing
                  (sprintf "these Optionality cases are reached by no neutral vocabulary: %A" missing))

          testCase "the reference vocabulary declares what it says it declares" (fun _ ->
              Expect.isEmpty (Declare.enumWireErrors refIdl) "the wire-mapped enum is well-formed"
              Expect.isEmpty (Declare.wireShapeErrors refIdl) "the declared wire shape is well-formed"

              Expect.equal
                  (Artifact.canonicalise refIdl)
                  refIdl
                  "the reference vocabulary is authored in canonical order (so the round-trip law reads as an equality)") ]

// ---------------------------------------------------------------------------
// Byte identity — the interpreter over the reference vocabulary.
//
// The vendored samples carry the FOREIGN-corpus half of this proof; what is added
// here is the remainder of the type model, with the expected bytes hand-authored to
// the canonical rules rather than captured from the encoder.
// ---------------------------------------------------------------------------

[<Tests>]
let byteIdentity =
    testList
        "Revision 114 — reference-vocabulary byte identity"
        [ testCase "every node fixture encodes to its canonical bytes" (fun _ ->
              for name, value, expected in nodeCases do
                  match Encode.encode refIdl value with
                  | Ok actual -> Expect.equal actual expected (sprintf "byte mismatch encoding '%s'" name)
                  | Error m -> failtestf "encode failed for '%s': %s" name m)

          testCase "every node fixture decodes back to the authored value" (fun _ ->
              for name, value, wire in nodeCases do
                  match Decode.decode refIdl wire with
                  | Ok actual -> Expect.equal actual value (sprintf "decode did not reconstruct '%s'" name)
                  | Error m -> failtestf "decode failed for '%s': %s" name m)

          testCase "the op root round-trips in both directions" (fun _ ->
              for name, value, expected in opCases do
                  match Encode.encodeOp refIdl value with
                  | Ok actual -> Expect.equal actual expected (sprintf "byte mismatch encoding op '%s'" name)
                  | Error m -> failtestf "encodeOp failed for '%s': %s" name m

                  match Decode.decodeOp refIdl expected with
                  | Ok actual -> Expect.equal actual value (sprintf "decodeOp did not reconstruct '%s'" name)
                  | Error m -> failtestf "decodeOp failed for '%s': %s" name m)

          testCase "negative control: a mutated field diverges from its wire" (fun _ ->
              let mutated =
                  VNode("note-1", "Note", [ "body", VUnion("Inline", [ "text", VStr "Updated hourly" ]) ])

              let _, _, expected = nodeCases |> List.find (fun (n, _, _) -> n = "note-1")

              match Encode.encode refIdl mutated with
              | Ok actual -> Expect.notEqual actual expected "negative control unexpectedly matched"
              | Error m -> failtestf "negative control failed to encode: %s" m) ]

// ---------------------------------------------------------------------------
// Revision 124 — the value-carrying union default, and the refusal beside it.
//
// Two claims, and the second is the load-bearing one.
//
//   (1) A payload-carrying `OmitDefault` generates encoder and decoder arms that
//       AGREE with the declaration, in F# and in TypeScript. `refIdl`'s
//       `Measure.value` carries `Slot.Fixed(0.0)`, and the two `measure-*` fixtures
//       stand on either side of it: `measure-1` authors the slot away from its
//       default (so the key is emitted), `measure-2` authors it exactly at the
//       default (so it is not, and decode restores it). The TypeScript half is
//       EXECUTED under node, which is the only round trip here that runs rather
//       than reads.
//
//   (2) A declaration the generator cannot render REFUSES, on every path. Before
//       this phase the literal emitters answered `None` and four of the six paths
//       that consult them fell back to always-emit or `dReq` — so an artefact
//       could contradict its own IDL with a green build. Each go-red case below
//       names one of those paths, and each of them PASSED (silently emitted a
//       module) against the pre-124 generator.
//
// The honesty boundary on the F# half: this suite cannot invoke the F# compiler,
// so what it pins is the emitted TEXT — that the omit test is a `match` against the
// payload-carrying literal and that the decoder restores the same literal. That the
// literal is legal in both a pattern and an expression position is a compile-time
// property, and the vocabulary whose generated module this repository actually
// COMPILES is the vendored `docIdl` one, which declares no such default.
// ---------------------------------------------------------------------------

/// A vocabulary carrying one deliberately UNRENDERABLE default, placed at the named slot.
/// `TMap` has no default literal in any backend — its JS form compares by reference and its
/// F# form is not a pattern — so it is the shape each case below plants.
let private unrenderable = VMap [ "k", VStr "v" ]

let private oneKind (fields: IdlField list) : IdlKind =
    { Tag = "Probe"
      Category = "content"
      Annotations = Annotations.Empty
      Fields = fields }

let private field (name: string) (t: IdlType) (opt: Optionality) : IdlField =
    { Name = name
      Type = t
      Opt = opt
      Aliases = []
      Keyed = false
      Presence = None
      Annotations = Annotations.Empty }

/// The smallest vocabulary that generates at all: one kind, one required string field.
let private probeIdl: Idl =
    { Kinds = [ oneKind [ field "text" TStr Required ] ]
      Unions = []
      Enums = []
      Records = []
      Defaults = []
      NodeFields = []
      Ops = []
      Wire = WireShape.Default
      Harden = HardenPolicy.Undeclared
      Contracts = [] }

let private badMapField = field "bag" (TMap TStr) (OmitDefault unrenderable)

/// Each formerly-silent path, as a vocabulary that plants the unrenderable default there.
let private silentPaths: (string * Idl) list =
    [ "record field",
      { probeIdl with
          Records =
              [ { Name = "Bag"
                  Params = []
                  Fields = [ badMapField ]
                  Annotations = Annotations.Empty
                  Inline = false } ]
          Kinds = [ oneKind [ field "bag" (TRecord("Bag", [])) Required ] ] }
      "union-case field",
      { probeIdl with
          Unions =
              [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                  Name = "Holder"
                  Params = []
                  Cases =
                    [ { Hosted = None
                        Tag = "Some"
                        Fields = [ badMapField ]
                        Annotations = Annotations.Empty } ]
                  Annotations = Annotations.Empty
                  Discrimination = UnionDiscrimination.Tagged } ]
          Kinds = [ oneKind [ field "held" (TUnion("Holder", [])) Required ] ] }
      "kind-spec field",
      { probeIdl with
          Kinds = [ oneKind [ badMapField ] ] }
      "node envelope field",
      { probeIdl with
          NodeFields = [ badMapField ] } ]

let private probeTags (idl: Idl) = idl.Kinds |> List.map _.Tag

let private isUnsupportedDefault (where: string) (r: Result<string, CodegenError>) =
    match r with
    | Error(CodegenError.UnsupportedDefault _) -> ()
    | Error other -> failtestf "%s: refused, but not as UnsupportedDefault: %A" where other
    | Ok _ -> failtestf "%s: an unrenderable default GENERATED a module — the silent divergence is back" where

[<Tests>]
let valueCarryingDefaults =
    testList
        "Revision 124 — value-carrying union defaults"
        [ testCase "the generated F# encoder tests the payload, not just the tag" (fun _ ->
              match Gen.fsharpModule "Phase124.Generated" (checkedOf refIdl) (refIdl.Kinds |> List.map _.Tag) with
              | Error e -> failtestf "codegen rejected the reference vocabulary: %A" e
              | Ok src ->
                  // The omit test is a MATCH (Revision 691) against the full literal — a tag-only
                  // test would omit the key for `Fixed(7.0)` too, which is a wire-visible lie.
                  Expect.stringContains
                      src
                      "(match s.Value with | Slot.Fixed(0.0) -> None"
                      "the encoder's omit test carries the payload"

                  // The decoder restores the SAME literal, so an absent key rebuilds a value the
                  // encoder will omit again — which is what makes the round trip closed.
                  Expect.stringContains
                      src
                      "dDef \"value\" __fs (decSlot dFloat) (Slot<_>.Fixed(0.0))"
                      "the decoder restores the payload-carrying default"

                  // And the smart constructor fills it, rather than taking it as a parameter.
                  Expect.stringContains src "Value = Slot<_>.Fixed(0.0)" "the smart constructor fills the default")

          testCase "the generated TypeScript predicate and literal carry the payload" (fun _ ->
              match Gen.typescriptModule (checkedOf refIdl) (refIdl.Kinds |> List.map _.Tag) with
              | Error e -> failtestf "TypeScript codegen rejected the reference vocabulary: %A" e
              | Ok src ->
                  Expect.stringContains
                      src
                      "s.value.$type === \"Fixed\" && s.value.value === 0"
                      "the TS omit predicate conjoins the tag test with a test per declared field"

                  Expect.stringContains
                      src
                      "{ $type: \"Fixed\", value: 0 }"
                      "the TS decoder restores the payload-carrying default")

          // The executed half. `measure-2` omits the slot on the wire and must come back with it;
          // `measure-1` carries a non-default payload and must keep it. Read against the F#
          // interpreter's own bytes, so a TS-only regression cannot hide behind a shared oracle.
          testCase "node round-trips both sides of the payload-carrying default" (fun _ ->
              match Gen.typescriptModule (checkedOf refIdl) (refIdl.Kinds |> List.map _.Tag) with
              | Error e -> failtestf "TypeScript codegen rejected the reference vocabulary: %A" e
              | Ok tsModule ->
                  let cases = nodeCases |> List.filter (fun (n, _, _) -> n.StartsWith "measure-")

                  Expect.isGreaterThanOrEqual
                      (List.length cases)
                      2
                      "both sides of the default must be present or the round trip is one-sided"

                  let jsStr (s: string) = Text.Json.JsonSerializer.Serialize s

                  let wireJs =
                      cases
                      |> List.map (fun (name, _, wire) -> sprintf "  [%s, %s]," (jsStr name) (jsStr wire))
                      |> String.concat "\n"

                  let harness =
                      tsModule
                      + "\n\nconst __wire = [\n"
                      + wireJs
                      + "\n];\n"
                      + "for (const [name, s] of __wire) {\n"
                      + "  const r = decodeNode(s);\n"
                      + "  console.log(name + '\\u0001' + (r.ok ? encodeNode(r.value) : 'DECODE-ERROR: ' + JSON.stringify(r.error)));\n"
                      + "}\n"

                  let tmp =
                      IO.Path.Combine(
                          IO.Path.GetTempPath(),
                          sprintf "fuaran-phase124-ts-%s.mjs" (Guid.NewGuid().ToString("N"))
                      )

                  IO.File.WriteAllText(tmp, harness)

                  try
                      match ChildProcess.run (ChildProcess.command "node" ("\"" + tmp + "\"")) with
                      | Error _ -> skiptest "node not on PATH — the executed TS round trip is skipped"
                      | Ok p ->
                          let stdout = p.Stdout
                          let stderr = p.Stderr

                          if p.Exit <> 0 then
                              failtestf "node failed running the generated TS module: %s" stderr

                          let got =
                              stdout.Replace("\r\n", "\n").Split('\n')
                              |> Array.filter (fun l -> l <> "")
                              |> Array.map (fun l ->
                                  let parts = l.Split('\u0001')
                                  parts[0], parts[1])
                              |> Map.ofArray

                          for name, _, wire in cases do
                              match Map.tryFind name got with
                              | Some actual ->
                                  Expect.equal actual wire (sprintf "TS round-trip bytes differ for '%s'" name)
                              | None -> failtestf "the TS module produced no output for '%s'" name
                  finally
                      try
                          IO.File.Delete tmp
                      with _ ->
                          ())

          // ---- the go-red half: each formerly-silent path refuses BY NAME ----

          // The positive control for the four go-red cases below. Without it, each of them
          // would pass just as happily if the probe vocabularies were unGENERATABLE for some
          // unrelated reason — a refusal that arrives for the wrong cause is a probe measuring
          // something other than the question it was asked.
          testCase "the probe vocabularies generate once the unrenderable default is removed" (fun _ ->
              let renderable (f: IdlField) =
                  if f.Name = "bag" then { f with Opt = Optional } else f

              let fix (idl: Idl) =
                  { idl with
                      Kinds =
                          idl.Kinds
                          |> List.map (fun k ->
                              { k with
                                  Fields = k.Fields |> List.map renderable })
                      Records =
                          idl.Records
                          |> List.map (fun r ->
                              { r with
                                  Fields = r.Fields |> List.map renderable })
                      Unions =
                          idl.Unions
                          |> List.map (fun u ->
                              { u with
                                  Cases =
                                      u.Cases
                                      |> List.map (fun c ->
                                          { c with
                                              Fields = c.Fields |> List.map renderable }) })
                      NodeFields = idl.NodeFields |> List.map renderable }

              for where, idl in silentPaths do
                  let ok = fix idl

                  match Gen.fsharpModule "Phase124.Control" (checkedOf ok) (probeTags ok) with
                  | Ok _ -> ()
                  | Error e -> failtestf "control (F#, %s): the probe vocabulary does not generate at all: %A" where e

                  match Gen.typescriptModule (checkedOf ok) (probeTags ok) with
                  | Ok _ -> ()
                  | Error e ->
                      failtestf "control (TypeScript, %s): the probe vocabulary does not generate at all: %A" where e)

          testCase "an unrenderable default refuses the F# module on every path" (fun _ ->
              for where, idl in silentPaths do
                  Gen.fsharpModule "Phase124.Bad" (checkedOf idl) (probeTags idl)
                  |> isUnsupportedDefault ("F#, " + where))

          testCase "an unrenderable default refuses the TypeScript module on every path" (fun _ ->
              // The TS backend had NO error case at all before this phase — no `Result`, no
              // refusal, nothing — so every one of these emitted a module whose omit tests
              // contradicted the vocabulary it was generated from. The node-envelope path is
              // absent here only because the TS envelope is emitted from the same
              // `tsSpecPieceOf` the kind-spec path already covers.
              for where, idl in silentPaths do
                  Gen.typescriptModule (checkedOf idl) (probeTags idl)
                  |> isUnsupportedDefault ("TypeScript, " + where))

          testCase "a PROJECTED kind's default is checked even though its constructor is not emitted" (fun _ ->
              // Revision 945 skips the generated smart constructor for a projected kind, and that
              // skip took the default check with it: the only leg that ran `defaultExpr` over a
              // kind's fields was the constructor. The encoder still emitted the field.
              let idl =
                  { probeIdl with
                      Kinds = [ oneKind [ badMapField ] ] }

              let projection: KindProjection =
                  { SpecDecl = "ProbeSpec = { Bag: Map<string, string> }"
                    Encoder = "and private encProbeSpec (s: ProbeSpec) : JVal = JObj []"
                    Decoder = "and private decProbeSpec (j: JVal) : Result<ProbeSpec, string> = Ok { Bag = Map.empty }"
                    Mk = None
                    MapMsg = None
                    RecordFields = None }

              let support =
                  { GenSupport.Empty with
                      KindProjections = Map.ofList [ "Probe", projection ] }

              Gen.fsharpModuleWith support "Phase124.Projected" (checkedOf idl) (probeTags idl)
              |> isUnsupportedDefault "F#, projected kind")

          testCase "the scaffold leg answers with the SAME typed case" (fun _ ->
              // Since Revision 252 `Gen.fsharpValue` returns the typed refusal itself, so "folded
              // into the same case" is an equality rather than a sentence match.
              let idl =
                  { probeIdl with
                      Kinds = [ oneKind [ badMapField ] ] }

              match Gen.fsharpValue (checkedOf idl) TNode (VNode("p", "Probe", [])) with
              | Ok _ -> failtest "the scaffold emitted source for a default it cannot render"
              | Error e ->
                  Expect.equal
                      e
                      (CodegenError.UnsupportedDefault(TMap TStr, unrenderable))
                      "the scaffold's refusal is the module emitters' own case")

          testCase "a nullary spelling of a case that TAKES a payload is refused, not mis-emitted" (fun _ ->
              // `VUnion(tag, [])` matched ANY union before Revision 124, so a default authored
              // without its payload emitted the bare tag — which for a case with fields is a
              // FUNCTION, not a value. Refusing is the honest answer; the declaration is wrong.
              let idl =
                  { probeIdl with
                      Unions =
                          [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                              Name = "Holder"
                              Params = []
                              Cases =
                                [ { Hosted = None
                                    Tag = "Of"
                                    Fields = [ field "n" TInt Required ]
                                    Annotations = Annotations.Empty } ]
                              Annotations = Annotations.Empty
                              Discrimination = UnionDiscrimination.Tagged } ]
                      Kinds = [ oneKind [ field "held" (TUnion("Holder", [])) (OmitDefault(VUnion("Of", []))) ] ] }

              // Revision 877 — the declaration check refuses it, so no backend is handed it.
              Expect.exists
                  (checkFaults idl)
                  (fun f ->
                      f.Contains
                          "the omit-at-default value does not fit the field's type (required field 'n' is absent)")
                  "the check refuses a payload-carrying case spelled nullary") ]

// ---------------------------------------------------------------------------
// The artifact round-trip law (task 1).
//
// Two statements, and both are needed. The BYTE law is what a third party depends
// on: whatever `parse` returns must render back to the document it came from. The
// STRUCTURAL law is the stronger one and is what proves nothing is dropped — an
// omitted family would still satisfy the byte law forever, because it would
// re-render identically.
// ---------------------------------------------------------------------------

[<Tests>]
let artifactRoundTrip =
    testList
        "Revision 114 — idl.json round-trip law"
        [ testCase "render (parse (render idl)) = render idl, for every neutral vocabulary" (fun _ ->
              for name, idl in roundTripVocabularies do
                  let text = Artifact.render idl

                  match Artifact.parse text with
                  | Error m -> failtestf "'%s': parse rejected its own rendering: %s" name m
                  | Ok reparsed ->
                      Expect.equal (Artifact.render reparsed.Idl) text (sprintf "'%s': bytes not stable" name))

          testCase "parse (render idl) = canonicalise idl, for every neutral vocabulary" (fun _ ->
              for name, idl in roundTripVocabularies do
                  match Artifact.parse (Artifact.render idl) with
                  | Error m -> failtestf "'%s': parse rejected its own rendering: %s" name m
                  | Ok reparsed ->
                      Expect.equal
                          reparsed
                          (checkedOf (Artifact.canonicalise idl))
                          (sprintf "'%s': the artifact does not carry the whole vocabulary" name))

          testCase "the reparsed vocabulary encodes and decodes identically" (fun _ ->
              // The law above is structural; this is the consequence a domain actually
              // cares about — a vocabulary loaded from bytes produces the same wire as the
              // one that was compiled.
              match Artifact.parse (Artifact.render refIdl) with
              | Error m -> failtestf "parse rejected its own rendering: %s" m
              | Ok reparsed ->
                  for name, value, expected in nodeCases do
                      match Encode.encode reparsed.Idl value with
                      | Ok actual -> Expect.equal actual expected (sprintf "loaded vocabulary re-encodes '%s'" name)
                      | Error m -> failtestf "loaded vocabulary failed to encode '%s': %s" name m

                  for name, value, wire in opCases do
                      match Encode.encodeOp reparsed.Idl value with
                      | Ok actual -> Expect.equal actual wire (sprintf "loaded vocabulary re-encodes op '%s'" name)
                      | Error m -> failtestf "loaded vocabulary failed to encode op '%s': %s" name m)

          // The value half of the law. `refIdl`'s own defaults are scalars (the F# emitter
          // admits nothing else), so without this the artifact's `IdlValue` projection
          // would be certified on four of its fifteen cases.
          testCase "every IdlValue case survives the round trip" (fun _ ->
              Expect.equal
                  (Artifact.canonicalise valueCoverageIdl)
                  valueCoverageIdl
                  "the coverage vocabulary is authored in canonical order"

              let cases = valueCoverageIdl.Defaults |> List.map _.Field |> Set.ofList

              let expected =
                  Set.ofList
                      [ "absent"
                        "bool"
                        "closure"
                        "enum"
                        "float"
                        "int"
                        "json"
                        "list"
                        "map"
                        "node"
                        "nodeEnv"
                        "opaque"
                        "record"
                        "str"
                        "union" ]

              Expect.equal cases expected "every IdlValue case is represented"

              match Artifact.parse (Artifact.render valueCoverageIdl) with
              | Error m -> failtestf "parse rejected the value-coverage vocabulary: %s" m
              | Ok reparsed ->
                  Expect.equal
                      reparsed
                      (checkedOf valueCoverageIdl)
                      "a value case is lost or altered by the round trip")

          // The ordering contract as a statement about VALUES: two vocabularies the
          // artifact cannot tell apart canonicalise to the same thing and parse back
          // identically. Without this, `canonicalise` could be the identity and the law
          // above would still hold.
          testCase "a reshuffled authoring canonicalises onto the same vocabulary" (fun _ ->
              Expect.notEqual unsortedCoverageIdl valueCoverageIdl "the reshuffled authoring is genuinely different"

              Expect.equal
                  (Artifact.canonicalise unsortedCoverageIdl)
                  valueCoverageIdl
                  "canonicalise does not normalise a reshuffled authoring"

              Expect.equal
                  (Artifact.render unsortedCoverageIdl)
                  (Artifact.render valueCoverageIdl)
                  "a reshuffle produces a diff in the artifact"

              match Artifact.parse (Artifact.render unsortedCoverageIdl) with
              | Error m -> failtestf "parse rejected the reshuffled rendering: %s" m
              | Ok reparsed ->
                  Expect.equal reparsed (checkedOf valueCoverageIdl) "the reshuffled artifact reads back canonically")

          // Revision 116 stated its acceptance as a test rather than as a claim about bytes
          // nobody re-renders: a vocabulary carrying the tokens the engine used to
          // hard-code emitted NO harden block, one that declared its own emitted it.
          //
          // **Revision 179 removed that branch**, which is why this case now reads the way
          // it does. The block's ABSENCE was a wire fact meaning one domain's tokens, so
          // the projection emits it unconditionally — every vocabulary here declares its
          // policy outright, whether it spells its own tokens or takes the default's.
          // `IdlArtifactTests` holds the phase's own laws; this is the census over every
          // round-trip vocabulary.
          testCase "the harden block is present for every vocabulary" (fun _ ->
              for name, idl in roundTripVocabularies do
                  let text = Artifact.render idl

                  Expect.stringContains
                      text
                      "\"harden\""
                      (sprintf "'%s': a rendered artifact declares its hardening policy" name))

          testCase "canonicalise is idempotent" (fun _ ->
              for name, idl in roundTripVocabularies do
                  let once = Artifact.canonicalise idl

                  Expect.equal (Artifact.canonicalise once) once (sprintf "'%s': canonicalise is not a fixpoint" name))

          // `transparentCase` is DERIVED — from the vocabulary's declared
          // `Harden.TransparentUnions` since Revision 116 — so the projection publishes it
          // per union for a third-party decoder and the reader deliberately ignores it,
          // reconstructing it from the declaration instead. Pinned, because "ignored on
          // purpose" and "forgotten" look identical in a passing round-trip otherwise.
          //
          // The union is named in this vocabulary's own words, which is the point: the
          // transparent set used to be a hard-coded name and is a declaration now.
          testCase "a derived transparentCase key is published and read back as derived" (fun _ ->
              let transparent =
                  { refIdl with
                      Unions =
                          [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                              Name = "Text"
                              Params = []
                              Cases =
                                [ { Hosted = None
                                    Tag = "Inline"
                                    Fields =
                                      [ { Name = "text"
                                          Type = TStr
                                          Opt = Required
                                          Aliases = []
                                          Keyed = false
                                          Presence = None
                                          Annotations = Annotations.Empty } ]
                                    Annotations = Annotations.Empty } ]
                              Annotations = Annotations.Empty
                              Discrimination = UnionDiscrimination.Tagged } ]
                      Harden =
                          { refIdl.Harden with
                              TransparentUnions = [ "Text", "Inline" ] }
                      Kinds = []
                      Ops = []
                      Records = []
                      Defaults = []
                      NodeFields = [] }

              let text = Artifact.render transparent
              Expect.stringContains text "\"transparentCase\": \"Inline\"" "the derived key is published"

              Expect.stringContains
                  text
                  "\"transparentUnions\""
                  "the DECLARATION the key derives from is published beside it"

              match Artifact.parse text with
              | Error m -> failtestf "parse rejected a transparent union: %s" m
              | Ok reparsed ->
                  Expect.equal
                      reparsed
                      (checkedOf (Artifact.canonicalise transparent))
                      "the derived key round-trips without becoming a declared one")

          testCase "an artifact from another encoding version is refused by name" (fun _ ->
              let text = (Artifact.render refIdl).Replace("\"version\": 1", "\"version\": 2")

              match Artifact.parseDetailed text with
              | Ok _ -> failtest "a future encoding version was accepted — a dropped family would be silent"
              | Error [ e ] ->
                  Expect.equal (e.Code, e.Path) (DecodeCode.OutOfRange, [ PathSegment.Key "version" ]) "at the version"
                  Expect.equal e.Expected "encoding version 1" "naming the version it can read"

                  Expect.equal
                      e.Message
                      (DecodeError.sentence DecodeCode.OutOfRange "encoding version 1" "encoding version 2")
                      "and, projected, the version it read"
              | Error es -> failtestf "one refusal, at the version: %A" es)

          testCase "a truncated artifact is refused rather than silently thinned" (fun _ ->
              match Artifact.parse "{\"version\": 1}" with
              | Ok _ -> failtest "an artifact with no families was accepted"
              | Error m -> Expect.stringContains m "kinds" "the refusal names the first family it could not find") ]

// ---------------------------------------------------------------------------
// The declaration triple (task 2) — vocabulary + declared support + host prelude,
// all three carried as files a domain holds.
// ---------------------------------------------------------------------------

[<Tests>]
let declarationTriple =
    testList
        "Revision 114 — the regeneration triple"
        [ testCase "render (parse (render support)) = render support" (fun _ ->
              let text = SupportArtifact.render support

              match SupportArtifact.parse text with
              | Error m -> failtestf "parse rejected its own rendering: %s" m
              | Ok reparsed -> Expect.equal (SupportArtifact.render reparsed) text "support bytes are not stable")

          testCase "parse (render support) = support — every channel survives" (fun _ ->
              match SupportArtifact.parse (SupportArtifact.render support) with
              | Error m -> failtestf "parse rejected its own rendering: %s" m
              | Ok reparsed ->
                  Expect.equal reparsed support "the support document does not carry the whole declared-support record")

          testCase "an empty support document round-trips and adds no keys" (fun _ ->
              // The KEY, quoted — the document's own prose says the words "splices" and
              // "host prelude", so a bare substring test would pass for the wrong reason.
              let text = SupportArtifact.render SupportDocument.Empty
              Expect.isFalse (text.Contains "\"docs\":") "a support-free document declares no docs"
              Expect.isFalse (text.Contains "\"splices\":") "nor splices"
              Expect.isFalse (text.Contains "\"hostPrelude\":") "nor a prelude"

              match SupportArtifact.parse text with
              | Error m -> failtestf "parse rejected the empty document: %s" m
              | Ok reparsed -> Expect.equal reparsed SupportDocument.Empty "the empty document round-trips")

          testCase "the host prelude is NAMED, not inlined" (fun _ ->
              // The declaration is a module name and a relative path — the prelude's SOURCE
              // stays the one file the domain compiles. Inlining it would mint a second copy
              // of a compiled artefact with nothing keeping the two equal.
              match support.HostPrelude with
              | None -> failtest "the reference support document declares no prelude"
              | Some p ->
                  Expect.equal p.Module "Fuaran.Core.Tests.ReferencePrelude" "the prelude names its module"
                  Expect.equal p.Path "ReferencePrelude.fs" "and a path relative to the document")

          // The acceptance criterion, on the neutral vocabulary: a domain holding the
          // three files regenerates its structural layer against the packaged engine,
          // with no sibling checkout involved. A demonstration at a whole domain's
          // scale is that domain's own gate, in that domain's repository — which is
          // the point of the claim, not an omission from it (DECISIONS.md D14).
          testCase "a vocabulary + support document loaded FROM BYTES regenerates the same module" (fun _ ->
              let emit (idl: Idl) (s: GenSupport) =
                  Gen.fsharpModuleWith
                      s
                      "Fuaran.Core.Tests.ReferenceGenerated"
                      (checkedOf idl)
                      (idl.Kinds |> List.map _.Tag)

              let fromMemory = emit refIdl support.Support

              let fromBytes =
                  match
                      Artifact.parse (Artifact.render refIdl), SupportArtifact.parse (SupportArtifact.render support)
                  with
                  | Ok idl, Ok doc -> emit idl.Idl doc.Support
                  | Error m, _ -> failtestf "the vocabulary did not load: %s" m
                  | _, Error m -> failtestf "the support document did not load: %s" m

              match fromMemory, fromBytes with
              | Ok a, Ok b -> Expect.equal b a "the triple loaded from bytes emits a different module"
              | Error e, _ -> failtestf "codegen rejected the in-memory triple: %A" e
              | _, Error e -> failtestf "codegen rejected the loaded triple: %A" e) ]

// ---------------------------------------------------------------------------
// The sanitisation floor and the codegen trust boundary (task 3).
//
// MOVED here from `IdlUiTests` rather than copied. `Sanitize.*` was already
// domain-neutral — pure string functions that never touch a vocabulary — and the
// `Trust` cases only needed a vocabulary to have kinds to harden, which `refIdl`
// supplies. Leaving them beside the UI vocabulary would have meant the engine's
// security floor left the repo with a domain's contract.
//
// Every Revision 96 case below FAILED against a pre-96 implementation; a regression
// here is a real divergence, not a style drift.
// ---------------------------------------------------------------------------

let private allow (m: string) (c: string) (h: string) : Trust.AllowEntry =
    { ModuleId = m
      ComponentId = c
      Hash = h }

[<Tests>]
let sanitisationFloor =
    testList
        "Revision 114 — the sanitisation floor (domain-neutral)"
        [ testCase "URL default-deny (dangerous/unknown schemes → about:blank; safe pass)" (fun _ ->
              Expect.equal (Sanitize.sanitizeUrlOrBlank "javascript:alert(1)") "about:blank" "javascript: blocked"
              Expect.equal (Sanitize.sanitizeUrlOrBlank "JAVA\tSCRIPT:alert(1)") "about:blank" "obfuscated js blocked"
              Expect.equal (Sanitize.sanitizeUrlOrBlank "vbscript:x") "about:blank" "vbscript blocked"
              Expect.equal (Sanitize.sanitizeUrlOrBlank "data:text/html,x") "about:blank" "data: blocked (unknown)"
              Expect.equal (Sanitize.sanitizeUrlOrBlank "//evil.com/x") "about:blank" "protocol-relative blocked"
              Expect.equal (Sanitize.sanitizeUrlOrBlank "/about") "/about" "relative allowed"
              Expect.equal (Sanitize.sanitizeUrlOrBlank "https://example.com") "https://example.com" "https allowed"
              Expect.equal (Sanitize.sanitizeUrlOrBlank "mailto:a@b.com") "mailto:a@b.com" "mailto allowed")

          testCase "attribute-key allowlist (data-*/aria-* only; on*/other rejected)" (fun _ ->
              Expect.isTrue (Sanitize.isAllowedAttributeKey "data-test") "data- allowed"
              Expect.isTrue (Sanitize.isAllowedAttributeKey "aria-label") "aria- allowed"
              Expect.isFalse (Sanitize.isAllowedAttributeKey "onclick") "on* rejected"
              Expect.isFalse (Sanitize.isAllowedAttributeKey "class") "arbitrary rejected")

          testCase "markdown scrub removes dangerous elements + schemes, keeps benign text" (fun _ ->
              let scrubbed =
                  Sanitize.scrubMarkdown "hello <script>alert(1)</script> world javascript:x"

              Expect.isFalse (scrubbed.Contains "<script") "script tag removed"
              Expect.isFalse (scrubbed.Contains "javascript:") "javascript scheme removed"
              Expect.stringContains scrubbed "hello" "benign text preserved"
              Expect.equal (Sanitize.scrubMarkdown "Updated hourly.") "Updated hourly." "benign markdown untouched")

          testCase "the scheme scrub cannot resurrect a spliced match (Revision 96)" (fun _ ->
              // Deleting the match splices the halves together and re-forms the pattern;
              // a single non-rescanning pass then emits it. The old code turned this input
              // into a live `javascript:alert(1)` — the sanitiser constructing the payload
              // it exists to remove.
              let scrubbed = Sanitize.scrubMarkdown "javascjavascript:ript:alert(1)"
              Expect.isFalse (scrubbed.Contains "javascript:") "no scheme reconstructed from the halves"

              let inHref =
                  Sanitize.scrubMarkdown "<a href=\"javascjavascript:ript:alert(1)\">x</a>"

              Expect.isFalse (inHref.Contains "javascript:") "nor in an href position"

              Expect.isFalse ((Sanitize.scrubMarkdown "vbscvbscript:ript:x").Contains "vbscript:") "same for vbscript:")

          testCase "inline on*= handlers are stripped from tag interiors (Revision 96)" (fun _ ->
              Expect.equal
                  (Sanitize.scrubMarkdown "<a href=\"x\" onclick=\"alert(1)\">x</a>")
                  "<a href=\"x\">x</a>"
                  "quoted handler removed"

              Expect.isFalse
                  ((Sanitize.scrubMarkdown "<img src=\"x\" onerror=alert(1)>").Contains "onerror")
                  "unquoted handler removed"

              Expect.isFalse
                  ((Sanitize.scrubMarkdown "<div onload>x</div>").Contains "onload")
                  "boolean handler removed")

          testCase "the tag-interior anchor leaves prose intact (Revision 96)" (fun _ ->
              // Without the anchor the scan matches whitespace-`on`-letter in ordinary
              // English and the boolean-attribute branch deletes the word from body text.
              let prose = "Only one once, online and onto the next."
              Expect.equal (Sanitize.scrubMarkdown prose) prose "words beginning `on` survive outside a tag")

          testCase "attribute values reject controls and angle brackets (Revision 96)" (fun _ ->
              Expect.isTrue (Sanitize.isSafeAttributeValue "plain value") "benign value passes"
              Expect.isTrue (Sanitize.isSafeAttributeValue "tab\there") "tab tolerated"
              Expect.isFalse (Sanitize.isSafeAttributeValue "a<b") "angle bracket rejected"
              Expect.isFalse (Sanitize.isSafeAttributeValue ("nul" + string (char 1) + "here")) "C0 control rejected"
              Expect.isFalse (Sanitize.isAllowedAttributeKey "style") "style rejected"

              let filtered =
                  Sanitize.sanitizeAttributes (
                      Map.ofList [ "data-ok", "fine"; "data-bad", "a<b"; "onclick", "alert(1)" ]
                  )

              Expect.equal (Map.toList filtered) [ "data-ok", "fine" ] "only the safe data- entry survives") ]

// ---------------------------------------------------------------------------
// Revision 291 — the floor is total, and the URL floor is the UI floor's.
//
// Every case here states its EXPECTED OUTPUT as a literal rather than comparing the
// scrub with itself, because a literal is the one oracle two pipelines can share: a
// pipeline that lowercased the string and took its indices from the copy (U+0130 is
// one unit in .NET's `ToLowerInvariant` and two in a JavaScript `toLowerCase`) would
// replace the wrong characters, and only the exact bytes show it.
// ---------------------------------------------------------------------------

/// U+0130, built by code point so the corpus does not depend on this file's encoding.
let private dotI = string (char 0x0130)

/// Run `f` and require it to finish: a sanitiser that does not terminate on hostile
/// input has failed whatever it would have returned. The bound is generous (a correct
/// run is microseconds); it exists so a regression fails this test rather than hanging
/// the suite.
let private terminates (label: string) (f: unit -> 'a) : 'a =
    let task = System.Threading.Tasks.Task.Run(fun () -> f ())

    if not (task.Wait(TimeSpan.FromSeconds 20.0)) then
        failtestf "%s did not terminate within 20s" label

    task.Result

let private containsScheme (scheme: string) (s: string) : bool =
    s.ToLowerInvariant().Contains(scheme + ":")

[<Tests>]
let sanitisationTotality =
    testList
        "Revision 291 — the sanitisation floor is total and case-insensitive on the original string"
        [ testCase "İ runs of 1, 3, 11 and 12 before a scheme, with and without a tail, are replaced exactly" (fun _ ->
              for scheme in [ "javascript"; "vbscript" ] do
                  for n in [ 1; 3; 11; 12 ] do
                      let run = String.replicate n dotI

                      for tail in [ ""; "alert(1)" ] do
                          let label = sprintf "%s after %d x U+0130, tail %A" scheme n tail

                          let plain =
                              terminates label (fun () -> Sanitize.scrubMarkdown (run + scheme + ":" + tail))

                          Expect.equal plain (run + "about:blank" + tail) (label + ": exact bytes")
                          Expect.isFalse (containsScheme scheme plain) (label + ": scheme absent")

                          let inHref =
                              terminates (label + " in href") (fun () ->
                                  Sanitize.scrubMarkdown ("<a href=\"" + run + scheme + ":" + tail + "\">x</a>"))

                          Expect.equal
                              inHref
                              ("<a href=\"" + run + "about:blank" + tail + "\">x</a>")
                              (label + " in href: exact bytes")

                          Expect.isFalse (containsScheme scheme inHref) (label + " in href: scheme absent"))

          testCase "case is folded on the original string: every spelling of the scheme is replaced" (fun _ ->
              Expect.equal (Sanitize.scrubMarkdown "JAVASCRIPT:x") "about:blankx" "upper"
              Expect.equal (Sanitize.scrubMarkdown "JaVaScRiPt:x") "about:blankx" "mixed"
              Expect.equal (Sanitize.scrubMarkdown "VbScRiPt:x") "about:blankx" "vbscript mixed"

              Expect.equal
                  (Sanitize.scrubMarkdown "a javascript:1 b JAVASCRIPT:2 c")
                  "a about:blank1 b about:blank2 c"
                  "several occurrences, one cursor"

              // The cursor advances past a replacement, so the resurrection guard of Revision 96
              // must still hold: `about:blank` interposed between the halves cannot rebuild it.
              let spliced = Sanitize.scrubMarkdown "javascjavascript:ript:alert(1)"
              Expect.isFalse (containsScheme "javascript" spliced) "no scheme reconstructed from the halves"

              Expect.isFalse
                  (containsScheme "vbscript" (Sanitize.scrubMarkdown "vbscvbscript:ript:x"))
                  "same for vbscript:")

          testCase "a lone surrogate before a scheme is neither a bypass nor a loop" (fun _ ->
              for lone in [ string (char 0xD800); string (char 0xDC00); string (char 0xDBFF) ] do
                  for scheme in [ "javascript"; "vbscript" ] do
                      let label = sprintf "%s after lone surrogate %04X" scheme (int lone[0])

                      let plain =
                          terminates label (fun () -> Sanitize.scrubMarkdown (lone + scheme + ":x"))

                      Expect.equal plain (lone + "about:blankx") (label + ": exact bytes")

                      let doubled =
                          terminates (label + " doubled") (fun () ->
                              Sanitize.scrubMarkdown (lone + lone + dotI + scheme + ":" + lone))

                      Expect.equal
                          doubled
                          (lone + lone + dotI + "about:blank" + lone)
                          (label + " doubled: exact bytes"))

          testCase "the handler and element scans take no index from a lowered copy" (fun _ ->
              for n in [ 1; 3; 12 ] do
                  let run = String.replicate n dotI

                  Expect.equal
                      (terminates "handler after İ run" (fun () ->
                          Sanitize.scrubMarkdown ("<a title=\"" + run + "\" onclick=\"alert(1)\">x</a>")))
                      ("<a title=\"" + run + "\">x</a>")
                      (sprintf "handler after %d x U+0130: exact bytes" n)

                  Expect.equal
                      (terminates "element after İ run" (fun () ->
                          Sanitize.scrubMarkdown (run + "<SCRIPT>alert(1)</SCRIPT>after")))
                      (run + "after")
                      (sprintf "element after %d x U+0130: exact bytes" n)

                  Expect.equal
                      (terminates "mixed after İ run" (fun () ->
                          Sanitize.scrubMarkdown (
                              "<a title=\"" + run + "\" ONCLICK=\"x\" href=\"" + run + "JAVASCRIPT:y\">z</a>"
                          )))
                      ("<a title=\"" + run + "\" href=\"" + run + "about:blanky\">z</a>")
                      (sprintf "handler and scheme after %d x U+0130: exact bytes" n)) ]

/// One clause of the URL floor, as the UI floor's `normalizeUrlForFloor` and
/// `isProtocolRelative` hold it: the input, and the sanitised URL or `None` for a refusal.
let private urlFloorClauses: (string * string * string option) list =
    [
      // The four protocol-relative spellings: a browser reads `\` as `/` and takes the rest
      // as an authority.
      "slash slash", "//evil.example/x", None
      "slash backslash", "/\\evil.example/x", None
      "backslash backslash", "\\\\evil.example/x", None
      "backslash slash", "\\/evil.example/x", None
      // Normalisation first: leading C0 and space are removed, then TAB / LF / CR anywhere,
      // so a pair hidden behind either is still the pair.
      "tab between the slashes", "/\t/evil.example", None
      "LF between the slashes", "/\n/evil.example", None
      "CR between the slashes", "/\r/evil.example", None
      "leading control before the pair", "\u0001//evil.example", None
      "leading NUL before the pair", "\u0000//evil.example", None
      "leading space and tab before the pair", " \t//evil.example", None
      "mixed pair behind controls", "\u001F\\\t/evil.example", None
      "trailing controls are removed too", "//evil.example\u0001\u0002", None
      // What stays allowed, because the browser reads it as a same-origin path.
      "a single leading backslash", "\\evil.example", Some "\\evil.example"
      "a plain absolute path", "/about", Some "/about"
      "a relative path", "about/us", Some "about/us"
      "interior VT is kept, not stripped", "/\u000B/host/x", Some "/\u000B/host/x"
      "interior FF is kept, not stripped", "/\u000C/host/x", Some "/\u000C/host/x"
      "interior tab inside a path is removed", "/a\tb", Some "/ab"
      "edge controls are removed", "\u0001 /about \u0002", Some "/about"
      "empty", "", Some ""
      "only controls", "\u0001\u0002 \t", Some ""
      // Scheme clauses the two floors already shared; kept so the table is the whole floor.
      "javascript behind a tab", "java\tscript:alert(1)", None
      "javascript behind a leading control", "\u0001javascript:alert(1)", None
      "vbscript", "vbscript:x", None
      "file", "file:///etc/passwd", None
      "unknown scheme", "data:text/html,x", None
      "https", "https://example.com/a?b#c", Some "https://example.com/a?b#c"
      "mailto", "mailto:a@b.example", Some "mailto:a@b.example"
      "https behind a leading control", "\u0001https://example.com", Some "https://example.com" ]

[<Tests>]
let urlFloorParity =
    testList
        "Revision 291 — the URL floor holds every clause the UI floor holds"
        [ testCase
              "each clause: the pair spellings are refused, a path is kept, the scheme floor is unchanged"
              (fun _ ->
                  for name, input, expected in urlFloorClauses do
                      Expect.equal (Sanitize.sanitizeUrl input) expected name)

          testCase "a refusal reaches the codegen boundary as the deny sentinel" (fun _ ->
              for name, input, expected in urlFloorClauses do
                  let blank = Sanitize.sanitizeUrlOrBlank input

                  match expected with
                  | None -> Expect.equal blank "about:blank" name
                  | Some accepted -> Expect.equal blank accepted name)

          testCase "a null URL is refused" (fun _ -> Expect.equal (Sanitize.sanitizeUrl null) None "null") ]

/// `Trust.harden`, unwrapped — Revision 180 widened its return to
/// `Result<_, CodegenError>` because the hardener now refuses an undeclared policy
/// rather than gating nothing through it. Every case below hardens `refIdl`, which
/// declares every member, so the refusal is unreachable here — and this helper says so
/// by FAILING loudly rather than by pattern-matching it away at each of the seven call
/// sites. A refusal arriving here would mean the reference vocabulary stopped declaring
/// a token, which is a finding and not a shape to absorb.
let private hardened (idl: Idl) (policy: Trust.Policy) (v: IdlValue) : IdlValue =
    match Trust.harden idl policy v with
    | Ok hardenedValue -> hardenedValue
    | Error e -> failtestf "the reference vocabulary must not be refused by the hardener: %s" (CodegenError.describe e)

[<Tests>]
let trustBoundary =
    testList
        "Revision 114 — the codegen trust boundary (domain-neutral)"
        [
          // Revision 116 — the claim this whole list rests on, stated as an assertion
          // rather than as the header comment it used to be. A vocabulary that
          // "supplies its own policy" and one that "happens to agree with the engine's
          // default" are indistinguishable in every test below; only this one can tell
          // them apart, and without it the floor could drift back to being hard-coded
          // while the suite stayed green.
          testCase "the reference vocabulary shares NO hardening token with the RETIRED default" (fun _ ->
              // Revision 180 — this used to read the tokens off `HardenPolicy.Default`.
              // That member is deleted, and the tokens are spelled HERE rather than the
              // assertion being deleted with it: what the test guards is that the
              // hardening floor is not quietly re-hard-coded to one domain's names, and
              // that claim outlives the record field it used to read them from. These
              // five strings are the exact set Revision 116 declared and Revision 180
              // retired; a future engine re-acquiring any of them reddens this case.
              let retired =
                  [ "gatedKind", "Custom", refIdl.Harden.GatedKind
                    "placeholderKind", "Markdown", refIdl.Harden.PlaceholderKind
                    "placeholderField", "text", refIdl.Harden.PlaceholderField
                    "textLiteralCase", "Literal", refIdl.Harden.TextLiteralCase
                    "valueLiteralCase", "Static", refIdl.Harden.ValueLiteralCase ]

              let r = refIdl.Harden

              for name, engineToken, ours in retired do
                  Expect.notEqual ours engineToken (sprintf "'%s' still spells the retired default's token" name)

              // The two field members are separate for a reason — a vocabulary may
              // spell the placeholder KIND's field and the literal CASE's field
              // differently, and this one does. Merging them would make such a
              // vocabulary unmodellable.
              Expect.notEqual
                  r.PlaceholderField
                  r.TextLiteralField
                  "the placeholder field and the literal-case field are separately declared")

          testCase "an unhashed gated node becomes an inert placeholder (never a live call)" (fun _ ->
              match hardened refIdl (trustPolicy [ allow "analytics" "trend-card" "whatever" ]) embed1 with
              | VNode(id, "Note", fields) ->
                  Expect.equal id "embed-1" "the placeholder preserves the node id"

                  match fields with
                  | [ (_, VUnion("Inline", [ (_, VStr label) ])) ] ->
                      Expect.stringContains label "inert placeholder" "labelled as inert"
                      Expect.stringContains label "trend-card" "names the gated component"
                  | _ -> failtest "unexpected placeholder shape"
              | VNode(_, "Embed", _) -> failtest "an unhashed gated node must NOT stay live"
              | _ -> failtest "unexpected node")

          testCase "allowlisted + hash-verified gated node passes through live" (fun _ ->
              match hardened refIdl (trustPolicy [ allow "deal-flow" "QualityRing" "abc123def456" ]) embedBounded1 with
              | VNode(_, "Embed", _) -> ()
              | _ -> failtest "an allowlisted + hash-matched gated node should stay live"

              match hardened refIdl (trustPolicy []) embedBounded1 with
              | VNode(_, "Note", _) -> ()
              | _ -> failtest "a non-allowlisted gated node must be gated to inert")

          testCase "hash mismatch is inert under StrictReplay, advisory-live under AdvisoryWarning" (fun _ ->
              match hardened refIdl (trustPolicy [ allow "deal-flow" "QualityRing" "WRONG" ]) embedBounded1 with
              | VNode(_, "Note", _) -> ()
              | _ -> failtest "a StrictReplay hash mismatch must be gated to inert"

              match hardened refIdl (trustPolicy [ allow "deal-flow" "TrendCard" "WRONG" ]) embedAdvisory1 with
              | VNode(_, "Embed", _) -> ()
              | _ -> failtest "an AdvisoryWarning hash mismatch should stay live (advisory)")

          testCase "a hostile URL and a hostile markdown body are cleaned before emission" (fun _ ->
              let hostileLink =
                  VNode(
                      "l",
                      "Link",
                      [ "href", VUnion("Fixed", [ "value", VStr "javascript:alert(document.cookie)" ])
                        "label", VUnion("Inline", [ "text", VStr "Click" ])
                        "onClick", VClosure ]
                  )

              match hardened refIdl (trustPolicy []) hostileLink |> Encode.encode refIdl with
              | Ok wire ->
                  Expect.isFalse (wire.Contains "javascript:") "the javascript: URL was sanitised out of the wire"
                  Expect.stringContains wire "about:blank" "replaced with the deny sentinel"
              | Error m -> failtestf "hostile link encode failed: %s" m

              let hostileMd =
                  VNode("m", "Note", [ "body", VUnion("Inline", [ "text", VStr "hi <script>evil()</script>" ]) ])

              match hardened refIdl (trustPolicy []) hostileMd |> Encode.encode refIdl with
              | Ok wire -> Expect.isFalse (wire.Contains "<script") "the script tag was scrubbed"
              | Error m -> failtestf "hostile markdown encode failed: %s" m)

          testCase "harden → scaffold emits inert, provenance-stamped source (no live gated node)" (fun _ ->
              match
                  Trust.scaffoldFSharp (trustPolicy []) (checkedOf refIdl) "wirehash-abc" "agent:reference" embed1
              with
              | Ok src ->
                  Expect.stringContains src "INERT" "carries the provenance trust-split invariant"
                  Expect.stringContains src "wirehash-abc" "carries the source wire hash"
                  Expect.stringContains src "NodeKind.Note" "emits the inert placeholder, not a live component"
                  Expect.isFalse (src.Contains "NodeKind.Embed") "no live gated construction in the generated source"
              | Error m -> failtestf "scaffold failed: %s" m) ]

// ---------------------------------------------------------------------------
// Revision 387 — the escaper's guarantee STOPS at host source (DECISIONS.md D124,
// amending D95).
//
// D95 and the `SourceLit` module doc once said a vocabulary built in code "still
// cannot put a byte of source into a generated module". That over-claimed: a
// `THosted` slot's `FSharp` / `Encode` / `Decode`, a `TFn` slot's `ClosureSig`, and
// every `support.json` entry are HOST SOURCE, spliced verbatim by design — escaping
// them would turn code into a string. The guarantee is scoped to IDL-authored
// text, and this test is why that scope is a measured fact rather than a sentence:
// it plants a hosted body that would be unsafe if it were spliced as DATA (a quote,
// a backslash, and a line break that starts a live source line) and asserts it
// reaches the generated module byte-for-byte, unescaped, while `Declare.errors`
// accepts it. The same text as IDL-authored prose (a kind's category) reaches no
// source line. If someone routes host source through the escaper, or starts
// validating it as data, this goes red and the trust boundary is re-decided in
// DECISIONS — never drifted.
// ---------------------------------------------------------------------------

/// The planted line: live source when it arrives as host source, a comment line when it
/// arrives as IDL-authored text.
let private plantedLine = "let planted387 = ()"

/// A hosted body that `SourceLit` would rewrite if it were data: a double quote, a
/// backslash, and a line break after which [[plantedLine]] is no longer covered by the `//`.
let private plantedHostBody =
    "(fun (d: System.DateOnly) -> JStr(d.ToString \"yyyy-MM-dd\")) // a backslash \\ then a break\n"
    + plantedLine

/// Whether some line of `src`, leading whitespace aside, BEGINS with the planted line —
/// i.e. it is source rather than the tail of a comment.
let private plantIsLive (src: string) =
    src.Split('\n')
    |> Array.exists (fun l -> l.TrimStart().StartsWith(plantedLine, StringComparison.Ordinal))

/// The probe vocabulary with one required hosted slot whose ENCODE expression is the plant.
let private hostedPlantIdl: Idl =
    { probeIdl with
        Kinds =
            [ oneKind
                  [ field "text" TStr Required
                    field
                        "when"
                        (THosted
                            { Refusal = Fuaran.Core.Idl.HostedRefusal.Sentence
                              FSharp = "System.DateOnly"
                              Encode = plantedHostBody
                              Decode = "(fun _ -> Error \"planted decoder\")"
                              Wire = None
                              Format = None })
                        Required ] ] }

[<Tests>]
let hostedSourceTrustBoundary =
    testList
        "Revision 387 — hosted source is trusted host code, outside the escaper"
        [ testCase "Declare.errors validates IDL-authored text, not host source: the plant is accepted" (fun _ ->
              Expect.isEmpty
                  (Declare.errors hostedPlantIdl)
                  "a hosted body is host source; validating it as data would be a different trust boundary, and D124 records this one")

          testCase "the plant reaches the generated F# module verbatim and live, never escaped" (fun _ ->
              match Gen.fsharpModule "Phase387.Hosted" (checkedOf hostedPlantIdl) (probeTags hostedPlantIdl) with
              | Error e -> failtestf "codegen refused the hosted plant: %A" e
              | Ok src ->
                  Expect.stringContains
                      src
                      plantedHostBody
                      "host source is spliced verbatim: the module carries the planted body byte-for-byte"

                  Expect.isFalse
                      (src.Contains(SourceLit.fsString plantedHostBody))
                      "the plant must not have passed through the escaper: host source is code, not a string"

                  Expect.isTrue
                      (plantIsLive src)
                      "the planted line is a live source line, exactly as its supplier wrote it")

          testCase "the same text as IDL-authored prose is refused before it reaches a module" (fun _ ->
              // The control half: D95's guarantee still holds for what the IDL authors. A category
              // is spliced into a comment. Revision 877 — built in code it no longer bypasses the check's
              // single-line rule: no entry takes a vocabulary the check has not admitted.
              let idl =
                  { probeIdl with
                      Kinds =
                          [ { oneKind [ field "text" TStr Required ] with
                                Category = "content\n" + plantedLine } ] }

              Expect.exists
                  (checkFaults idl)
                  (fun f -> f.Contains "the category carries a line break")
                  "the check refuses the line break, so IDL-authored text never becomes a live source line") ]

// ---------------------------------------------------------------------------
// Revision 125 — the GENERATIVE property over declared defaults.
//
// Revision 124 gave the two backends a payload-carrying union default and a typed
// refusal on every formerly-silent path, and certified it BY CASE: a
// payload-carrying fixture, plus a go-red probe per path. A case proves a case.
// What a case cannot prove is that the two backends AGREE on a shape nobody
// thought to write a case for — and they must. When this property was written
// `tsDefaultLit` took its admissibility from `tsIsDefault` while `fsDefaultLit`
// decided its own; since Revision 524 the rule is shared by construction: both are
// printers of the one `LiteralTraversal` over `Decl.literal`. The property stays
// as the go-red for that sharing being undone, in either direction. One drift
// emits an F# encoder whose omit test has no TypeScript counterpart; the other
// refuses a module in one language and ships it in the other. Both are green builds.
//
// So this walks the neutral vocabularies, plants a DRAWN default at a drawn
// field, and asserts the two answers agree — over hundreds of (type, value)
// pairs including the mismatched ones, which is where a refusal has to arrive.
//
// **The ask this answers phrased the property as "every representable default
// has a literal", and that is FALSE and must not be asserted.** Several
// representable defaults are refused on purpose and correctly: a `HostOnly`
// slot's placeholder is a host expression with no pattern spelling, a non-empty
// list has no `List.isEmpty` analogue, a non-finite float has no F# literal, a
// declared transparent union case is bare on the wire. The honest property is
// AGREEMENT plus a NAMED refusal — which is what Revision 124's own design argues
// for, and what would actually go red if it were undone.
// ---------------------------------------------------------------------------

/// A deterministic draw over the IDL VALUE model for a declared type. `wellFormed`
/// asks for a value the type can carry; otherwise the draw deliberately mismatches,
/// because a property that only ever plants well-formed defaults never reaches a
/// refusal and certifies half the claim.
let rec private drawValue
    (idl: Idl)
    (wellFormed: bool)
    (depth: int)
    (t: IdlType)
    (r: ConfRng.T)
    : IdlValue * ConfRng.T =
    let pick (n: int) (r: ConfRng.T) = ConfRng.intBelow n r

    if not wellFormed then
        // A value of a SHAPE the declared type does not carry. Every backend must
        // refuse these, and refuse them identically.
        let k, r = pick 4 r

        match k with
        | 0 -> VStr "mismatched", r
        | 1 -> VInt 7, r
        | 2 -> VList [ VInt 1; VInt 2 ], r
        | _ -> VOpaque, r
    else
        match t with
        | TStr -> VStr "d", r
        | TInt ->
            let v, r = pick 5 r
            VInt v, r
        | TBool ->
            let v, r = pick 2 r
            VBool(v = 0), r
        | TFloat ->
            // The non-finite draw is deliberate: it has no F# literal, so it is one of
            // the shapes both backends must REFUSE, and refusing it is a real answer.
            let v, r = pick 4 r

            (if v = 3 then VFloat nan else VFloat(float v)), r
        | TEnum n ->
            match idl.Enums |> List.tryFind (fun e -> e.Name = n) with
            | Some e when not (List.isEmpty e.Cases) ->
                let i, r = pick (List.length e.Cases) r
                VEnum(List.item i e.Cases), r
            | _ -> VEnum "Unknown", r
        | TList inner ->
            // Empty (renderable) and non-empty (refused — the encoder's omit test for a
            // list is `List.isEmpty`, which has no non-empty analogue) are BOTH drawn.
            let n, r = pick 2 r

            if n = 0 || depth <= 0 then
                VList [], r
            else
                let v, r = drawValue idl true (depth - 1) inner r
                VList [ v ], r
        | TUnion(n, _) ->
            match idl.Unions |> List.tryFind (fun u -> u.Name = n) with
            | Some u when not (List.isEmpty u.Cases) ->
                let i, r = pick (List.length u.Cases) r
                let c = List.item i u.Cases

                if depth <= 0 then
                    VUnion(c.Tag, []), r
                else
                    // The PAYLOAD-CARRYING shape the ask named. Each declared field of the
                    // drawn case is filled, so this reaches `VUnion(tag, [(name, value)])`
                    // and its nested forms rather than only the nullary spelling.
                    let fields, r =
                        ((([]: (string * IdlValue) list), r), c.Fields)
                        ||> List.fold (fun (acc, r) f ->
                            let v, r = drawValue idl true (depth - 1) f.Type r
                            acc @ [ f.Name, v ], r)

                    VUnion(c.Tag, fields), r
            | _ -> VUnion("Missing", []), r
        | TRecord(n, _) ->
            match idl.Records |> List.tryFind (fun rc -> rc.Name = n) with
            | Some rc when depth > 0 ->
                let fields, r =
                    ((([]: (string * IdlValue) list), r), rc.Fields)
                    ||> List.fold (fun (acc, r) f ->
                        let v, r = drawValue idl true (depth - 1) f.Type r
                        acc @ [ f.Name, v ], r)

                VRecord fields, r
            | _ -> VRecord [], r
        | TMap _ -> VMap [], r
        | TJson -> VJson(JStr "j"), r
        | TClosure
        | TFn _ -> VClosure, r
        | TOpaque -> VOpaque, r
        | THosted _ -> VJson(JStr "hosted"), r
        | TNode -> VNode("n", "Missing", []), r
        | TVar _ -> VStr "var", r
        | TKind -> VUnion("Missing", []), r
        | TOp -> VUnion("Missing", []), r
        // Revision 639 — a canonical spelling of each string-borne scalar, and empty composites.
        | TInt64 -> VStr "0", r
        | TDecimal -> VStr "0", r
        | TBytes -> VStr "", r
        | TTimeOfDay -> VStr "00:00:00", r
        | TDuration -> VStr "0s", r
        | TTuple _
        | TSet _
        | TKeyedMap _ -> VList [], r

/// Plant `d` as the declared default of the field at `index`, counted in EXACTLY the order
/// `allFields` above lists them (kinds, ops, union cases, records, node fields), leaving every
/// other field alone. The `let` bindings are sequenced deliberately: a record-construction
/// expression would leave the counter's order to the order the fields happen to be written in.
let private plantDefault (idl: Idl) (index: int) (d: IdlValue) : Idl =
    let mutable seen = -1

    let at (f: IdlField) =
        seen <- seen + 1

        if seen = index then { f with Opt = OmitDefault d } else f

    let kinds =
        idl.Kinds
        |> List.map (fun k ->
            { k with
                Fields = k.Fields |> List.map at })

    let ops =
        idl.Ops
        |> List.map (fun o ->
            { o with
                Fields = o.Fields |> List.map at })

    let unions =
        idl.Unions
        |> List.map (fun u ->
            { u with
                Cases =
                    u.Cases
                    |> List.map (fun c ->
                        { c with
                            Fields = c.Fields |> List.map at }) })

    let records =
        idl.Records
        |> List.map (fun rc ->
            { rc with
                Fields = rc.Fields |> List.map at })

    let nodeFields = idl.NodeFields |> List.map at

    { idl with
        Kinds = kinds
        Ops = ops
        Unions = unions
        Records = records
        NodeFields = nodeFields }

/// The declaration that holds the field at `index`, counted in [[allFields]]'s order.
type private Owner =
    | OwnerKind of tag: string
    | OwnerCase of union: string * tag: string
    | OwnerRecord of name: string
    | OwnerOther

let private ownerAt (idl: Idl) (index: int) : Owner =
    [ for k in idl.Kinds do
          for _ in k.Fields -> OwnerKind k.Tag
      for o in idl.Ops do
          for _ in o.Fields -> OwnerOther
      for u in idl.Unions do
          for c in u.Cases do
              for _ in c.Fields -> OwnerCase(u.Name, c.Tag)
      for r in idl.Records do
          for _ in r.Fields -> OwnerRecord r.Name
      for _ in idl.NodeFields -> OwnerOther ]
    |> List.tryItem index
    |> Option.defaultValue OwnerOther

/// Whether `v`, a value at `t`, holds a value of `owner` itself (the same union case, the same record or a
/// node of the same kind) that carries the member `name`, directly or through a holder. A default of that
/// shape is a defect of the declaration check, which this property does not draw: `Declare.errors` tests
/// the carried member against its default by encoding the default, which carries the member again, and the
/// check overflows the stack instead of answering.
let rec private holdsOwnDeclaringType (idl: Idl) (owner: Owner) (name: string) (t: IdlType) (v: IdlValue) : bool =
    let carries (members: (string * IdlValue) list) =
        members |> List.exists (fun (n, _) -> n = name)

    let within (fields: IdlField list) (members: (string * IdlValue) list) =
        members
        |> List.exists (fun (memberName, m) ->
            fields
            |> List.tryFind (fun f -> f.Name = memberName)
            |> Option.exists (fun f -> holdsOwnDeclaringType idl owner name f.Type m))

    match t, v with
    | TUnion(n, _), VUnion(tag, members) ->
        (owner = OwnerCase(n, tag) && carries members)
        || (idl.Unions
            |> List.tryFind (fun u -> u.Name = n)
            |> Option.bind (fun u -> u.Cases |> List.tryFind (fun c -> c.Tag = tag))
            |> Option.exists (fun c -> within c.Fields members))
    | TRecord(n, _), VRecord members ->
        (owner = OwnerRecord n && carries members)
        || (idl.Records
            |> List.tryFind (fun r -> r.Name = n)
            |> Option.exists (fun r -> within r.Fields members))
    | TNode, VNode(_, kind, members) ->
        (owner = OwnerKind kind && carries members)
        || (idl.Kinds
            |> List.tryFind (fun k -> k.Tag = kind)
            |> Option.exists (fun k -> within k.Fields members))
    | (TList inner | TSet inner), VList items -> items |> List.exists (holdsOwnDeclaringType idl owner name inner)
    | TTuple components, VList items when List.length components = List.length items ->
        List.zip components items
        |> List.exists (fun (t, v) -> holdsOwnDeclaringType idl owner name t v)
    | TMap inner, VMap entries -> entries |> List.exists (snd >> holdsOwnDeclaringType idl owner name inner)
    | _ -> false

[<Tests>]
let declaredDefaultProperty =
    testList
        "Idl.DeclaredDefault"
        [ testCase "the two backends AGREE on every drawn declared default (Revision 125)"
          <| fun _ ->
              let mutable rng = ConfRng.ofSeed 1250913
              let mutable disagreements = []
              let mutable unnamed = []
              let mutable rendered = 0
              let mutable refused = 0
              let mutable unionPayloadsRendered = 0
              let mutable checkRefused = 0
              let mutable selfHoldingSkipped = 0

              // **This property admitted ONE named divergence when Revision 125 first ran it, and
              // admits none now.** A default whose case is a DECLARED TRANSPARENT union case was
              // refused by `tsIsDefault` (such a case is on the wire BARE, so a `$type`-tagged
              // predicate would be about a value the JS encoder never sees) and rendered by
              // `fsDefaultLit` (whose omit test is a pattern match on the HOST value, where the
              // case is not transparent at all). Both locally correct, and the pair wrong: the
              // vocabulary generated in one host and refused in the other. The 2026-09-13 ruling
              // (DECISIONS D33) is that the backends must AGREE, and `Gen.isDeclaredTransparentCase`
              // is now the one predicate both consult. So the admission is GONE — a transparent-case
              // default lands in the `Error, Error` arm below with every other refusal, and any
              // `Ok`/`Error` split at all is a disagreement this property fails on.

              for iteration in 0..399 do
                  let vi, r = ConfRng.intBelow (List.length neutralVocabularies) rng
                  let name, idl = List.item vi neutralVocabularies
                  let fields = allFields idl
                  let fi, r = ConfRng.intBelow (List.length fields) r
                  let field = List.item fi fields
                  let wf, r = ConfRng.intBelow 4 r
                  let value, r = drawValue idl (wf > 0) 2 field.Type r
                  rng <- r

                  let planted = plantDefault idl fi value
                  let tags = probeTags planted

                  let selfHolding =
                      holdsOwnDeclaringType planted (ownerAt planted fi) field.Name field.Type value

                  // Revision 877 — a default the declaration check refuses reaches neither backend: the
                  // agreement is over the vocabularies it admits.
                  let verdicts =
                      if selfHolding then
                          None
                      else
                          match Declare.check planted with
                          | Ok vocabulary ->
                              Some(
                                  Gen.fsharpModule "Phase125.Property" vocabulary tags,
                                  Gen.typescriptModule vocabulary tags
                              )
                          | Error _ -> None

                  let where =
                      sprintf
                          "iteration %d, vocabulary %s, field '%s' : %A, default %A"
                          iteration
                          name
                          field.Name
                          field.Type
                          value

                  match verdicts with
                  | None when selfHolding -> selfHoldingSkipped <- selfHoldingSkipped + 1
                  | None -> checkRefused <- checkRefused + 1
                  | Some(Ok _, Ok _) ->
                      rendered <- rendered + 1

                      match value with
                      | VUnion(_, _ :: _) -> unionPayloadsRendered <- unionPayloadsRendered + 1
                      | _ -> ()
                  | Some(Error fe, Error te) ->
                      refused <- refused + 1

                      // A refusal must be the NAMED one. An untyped failure is the class
                      // Revision 124 folded away, and it would satisfy an agreement law while
                      // telling a caller nothing about what it has to fix.
                      match fe, te with
                      | CodegenError.UnsupportedDefault _, CodegenError.UnsupportedDefault _ -> ()
                      | _ -> unnamed <- (where, sprintf "F#=%A TS=%A" fe te) :: unnamed
                  | Some(Ok _, Error te) ->
                      disagreements <-
                          (where, sprintf "F# rendered it; TypeScript refused with %A" te)
                          :: disagreements
                  | Some(Error fe, Ok _) ->
                      disagreements <-
                          (where, sprintf "TypeScript rendered it; F# refused with %A" fe)
                          :: disagreements

              Expect.isEmpty
                  disagreements
                  (sprintf
                      "the F# and TypeScript backends disagreed about whether a declared default is renderable. Both are printers of the one `LiteralTraversal` over `Decl.literal` (Revision 524), so the rule is shared by construction — a disagreement means that sharing has been undone. Cases: %A"
                      disagreements)

              Expect.isEmpty
                  unnamed
                  (sprintf
                      "a default was refused by something other than CodegenError.UnsupportedDefault, which is the untyped-refusal class Revision 124 folded away: %A"
                      unnamed)

              // The non-vacuity guard. Agreement holds trivially over a sample in which
              // every default rendered, or in which every one was refused — and either
              // shape is easy to fall into (drawing only well-formed values gives the
              // first). The counts are asserted, and the payload-carrying union count
              // separately, because THAT is the shape this phase's ask was about and the
              // one that would silently stop being drawn if the generator narrowed.
              // The drawn defaults the check cannot answer for are counted, never silent: the inputs the
              // property ran stay above a floor, and the skipped share below a bound.
              let ran = 400 - selfHoldingSkipped

              printfn
                  "Revision 125 property: %d of 400 drawn defaults ran; %d skipped as holding their own declaring type"
                  ran
                  selfHoldingSkipped

              Expect.isGreaterThan ran 380 "the property ran on more than 380 of its 400 drawn defaults"

              Expect.isLessThan
                  (float selfHoldingSkipped / 400.0)
                  0.05
                  "under 5% of the drawn defaults hold their own declaring type"

              Expect.isGreaterThan rendered 20 "the sample barely rendered any default, so agreement is near-vacuous"
              Expect.isGreaterThan checkRefused 20 "the sample drew defaults the declaration check refuses"

              Expect.isGreaterThan
                  refused
                  20
                  "the sample barely refused any default, so the refusal half is near-vacuous"

              Expect.isGreaterThan
                  unionPayloadsRendered
                  5
                  "the sample rendered almost no PAYLOAD-CARRYING union default — the shape this property exists to hold, and the one a narrowed generator would stop producing without failing anything else"

          // The property above is an agreement law, and an agreement law is satisfied by
          // two backends that both refuse everything. This is the assertion that goes red
          // if Revision 124's payload-carrying rendering is ever undone: a concrete
          // value-carrying default, in the shape the 2026-09-06 ask named, rendered by
          // BOTH backends. Stated as an equality on the emitted text rather than on a
          // verdict, so a backend that starts emitting the bare tag for a case that takes
          // arguments — a FUNCTION where a value belongs — fails here too.
          testCase "a payload-carrying union default renders in both backends, with its payload"
          <| fun _ ->
              let idl = refIdl
              let fields = allFields idl

              let index =
                  fields
                  |> List.tryFindIndex (fun f ->
                      match f.Type with
                      | TUnion(n, _) ->
                          idl.Unions
                          |> List.exists (fun u ->
                              u.Name = n && u.Cases |> List.exists (fun c -> not (List.isEmpty c.Fields)))
                      | _ -> false)

              match index with
              | None ->
                  failtest
                      "the reference vocabulary declares no field of a union with a value-carrying case, so this assertion measures nothing"
              | Some i ->
                  let field = List.item i fields

                  let unionName =
                      match field.Type with
                      | TUnion(n, _) -> n
                      | _ -> ""

                  let u = idl.Unions |> List.find (fun u -> u.Name = unionName)
                  let c = u.Cases |> List.find (fun c -> not (List.isEmpty c.Fields))

                  let payload, _ =
                      ((([]: (string * IdlValue) list), ConfRng.ofSeed 1), c.Fields)
                      ||> List.fold (fun (acc, r) f ->
                          let v, r = drawValue idl true 2 f.Type r
                          acc @ [ f.Name, v ], r)

                  let planted = plantDefault idl i (VUnion(c.Tag, payload))
                  let tags = probeTags planted

                  match Gen.fsharpModule "Phase125.Payload" (checkedOf planted) tags with
                  | Error e ->
                      failtestf
                          "the F# backend refused a payload-carrying union default (%s.%s) — Revision 124 renders these, so this is that rendering undone: %A"
                          unionName
                          c.Tag
                          e
                  | Ok src ->
                      Expect.stringContains
                          src
                          (unionName + "." + c.Tag + "(")
                          "the case is APPLIED to its payload, not emitted as a bare tag (a bare tag for a case that takes arguments is a function where a value belongs)"

                  match Gen.typescriptModule (checkedOf planted) tags with
                  | Error e ->
                      failtestf
                          "the TypeScript backend refused a payload-carrying union default (%s.%s) that F# rendered: %A"
                          unionName
                          c.Tag
                          e
                  | Ok src ->
                      Expect.stringContains
                          src
                          ("=== \"" + c.Tag + "\"")
                          "the TS omit predicate tests the discriminator, and (Revision 124) conjoins a test per declared field"

          // The 2026-09-13 ruling (DECISIONS D33), certified by case beside the property above.
          // The property says the backends AGREE; this says WHICH way they agree on the one class
          // where they used not to, and it isolates the cause: the two halves plant the SAME
          // default of the SAME shape at the SAME field of the SAME vocabulary, and differ in
          // exactly one bit — whether `Harden.TransparentUnions` declares the case transparent.
          // A refusal that survived the second half would be a refusal of the SHAPE, which is not
          // what was ruled and would silently narrow every payload-carrying default with it.
          testCase
              "a DECLARED TRANSPARENT case as a default is refused by BOTH backends, and only because it is transparent"
          <| fun _ ->
              // `miniIdl` declares `TextSource.Literal` transparent in its own policy —
              // since Revision 180 outright, where it used to inherit the declaration from
              // `HardenPolicy.Default`. So this is the live class, not a synthetic one.
              let idl = Fuaran.Core.Tests.MiniIdl.miniIdl

              Expect.equal
                  (idl.Unions
                   |> List.tryFind (fun u -> u.Name = "TextSource")
                   |> Option.bind (TransparentUnion.tag idl.Harden))
                  (Some "Literal")
                  "the fixture must actually declare the transparent case, or this test measures nothing"

              let fields = allFields idl

              let index =
                  fields
                  |> List.tryFindIndex (fun f ->
                      match f.Type with
                      | TUnion("TextSource", []) -> true
                      | _ -> false)

              match index with
              | None ->
                  failtest "the fixture declares no field of the transparent union, so this assertion measures nothing"
              | Some i ->
                  let deflt = VUnion("Literal", [ "text", VStr "d" ])

                  let generate (v: Idl) =
                      let planted = plantDefault v i deflt
                      let tags = probeTags planted

                      Gen.fsharpModule "Phase125.Transparent" (checkedOf planted) tags,
                      Gen.typescriptModule (checkedOf planted) tags

                  // Transparent — both must refuse, and with the TYPED refusal.
                  match generate idl with
                  | Error(CodegenError.UnsupportedDefault _), Error(CodegenError.UnsupportedDefault _) -> ()
                  | Ok _, _ ->
                      failtest
                          "the F# backend RENDERED a default whose case is a declared transparent case. That is the pre-ruling asymmetry: the case is bare on the wire, the TypeScript backend cannot test for it, and a default only one host honours is not a default (DECISIONS D33, ruled 2026-09-13)"
                  | _, Ok _ ->
                      failtest
                          "the TypeScript backend rendered a transparent-case default that the F# backend refused — the asymmetry, back in the other direction"
                  | fe, te -> failtestf "both backends refused, but not with UnsupportedDefault: F#=%A TS=%A" fe te

                  // The go-red half. Same vocabulary, same field, same value — the case merely
                  // stops being declared transparent, and both backends must now render it.
                  let opaque =
                      { idl with
                          Harden =
                              { idl.Harden with
                                  TransparentUnions = [] } }

                  match generate opaque with
                  | Ok fs, Ok ts ->
                      Expect.stringContains
                          fs
                          "TextSource.Literal("
                          "the F# literal applies the case to its payload once the case is no longer transparent"

                      Expect.stringContains
                          ts
                          "=== \"Literal\""
                          "the TS predicate tests the discriminator once the case is no longer bare on the wire"
                  | fe, te ->
                      failtestf
                          "a payload-carrying union default was refused even with NO transparent case declared, so the refusal above is about the SHAPE and not about transparency — the ruling narrowed more than it was supposed to: F#=%A TS=%A"
                          fe
                          te ]
