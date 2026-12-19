module Fuaran.Core.Tests.IdlSpikeTests

open System
open System.IO
open System.Diagnostics
open Expecto
open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Tests.MiniIdl

module G = Fuaran.Core.Tests.MiniGenerated

// ---------------------------------------------------------------------------
// Revision 316 — IDL inversion spike gate. Proves the IDL drives the codec in BOTH
// directions, byte-for-byte:
//   * authored `IdlValue` --encode--> canonical wire  (authoring leg)
//   * canonical wire --decode--> IdlValue --encode--> canonical wire  (round-trip)
// The expected bytes are a vendored snapshot, so the gate is self-contained and
// never vacuous; a drift guard checks the snapshot still matches the live
// `Fuaran-UI/wire-format-fixtures` corpus when it is checked out alongside.
//
// Two proof layers: the schema-DRIVEN interpreter (Encode/Decode walk the IDL at
// runtime, round-tripping the corpus, incl. generics — Revision 316 + 317 inc. 1),
// and *real code emission* (Revision 317 inc. 2–3): `Gen.fsharpModule` emits a
// compiling F# module (`MiniGenerated.fs`, in the build) for all 8 kinds, handling
// every feature class — optionals, generics (`Binding<'T>` by codec-passing),
// lists, and node nesting. Its generated encoder round-trips heading/badge/button/
// stack byte-identical; a drift guard checks the generator still reproduces it.
// ---------------------------------------------------------------------------

// Vendored wire snapshots load from the golden store (regenerate with
// `render generated`); the spike's own `expected` literal is retired.
let private expected = Snapshots.loadPaired "spike" cases
let private expectedMap = Map.ofList expected

let private wire (name: string) =
    match Map.tryFind name expectedMap with
    | Some s -> s
    | None -> failwithf "no vendored wire snapshot for '%s'" name

/// The kinds the generated F# encoder (`MiniGenerated.fs`) covers — the 6-kind slice
/// (Fuaran-UI 0.2.0: Card / Stack unified into `Box`, Divider retired), plus
/// `Tabs`, the Revision 689 `'Msg`-threading spike kind. This list and the one in
/// `GeneratedModules.regen` (the tool's `render generated`) must stay in step: the generative
/// conformance test samples from the whole IDL but compares against a TS module
/// built from THIS list, so a kind missing here shows up as `"kind":undefined` on
/// the TS side rather than as a missing-kind error.
let private generatedKinds =
    [ "Heading"; "Badge"; "Button"; "Metric"; "Box"; "Markdown"; "Tabs" ]

/// The corpus's `nodes/` family. Resolved through the shared locator (Revision 130), which
/// anchors at the repository's main working tree rather than climbing from wherever the
/// binary happens to be running — a linked worktree never reached it, so this guard silently
/// did nothing in every worktree gate.
[<Literal>]
let private corpusFamily = "nodes"

/// The committed generated module, at the path `render generated` writes it to.
let private miniGeneratedFile = "tests/Fuaran.Core.Idl.Tests/MiniGenerated.fs"

/// The command that regenerates both of this file's held artefacts.
let private regenerate =
    "dotnet run --project tools/Fuaran.Core.Tools -- render generated"

/// A held artefact that is ABSENT is red, naming the file and the command that writes it (Revision 499):
/// a guard that skipped here read green over a deleted artefact, where every other held artefact
/// fails.
let private requireOnDisk (rel: string) (path: string) =
    if not (File.Exists path) then
        failtestf "%s is not on disk (%s) — a held artefact is never absent; regenerate it with: %s" rel path regenerate

/// A wire string crafted to break out of a source literal + inject code (Revision 321).
let private hostile = "x\"; PWNED(); \\ </script>\n\t<&>"

let private hostileNode =
    VNode(
        "h",
        "Heading",
        [ "level", VInt 1
          "text", VUnion("Literal", [ "text", VStr hostile ])
          "variant", VEnum "Standard" ]
    )

/// The trusted (interpreter) wire for the hostile node — the scaffold backends
/// must reproduce exactly (payload stays inert escaped data).
let private trustedWire =
    lazy
        (match Encode.encode miniIdl hostileNode with
         | Ok w -> w
         | Error e -> failwithf "interpreter failed to encode the hostile node: %s" e)

/// Revision 124 — `Gen.typescriptModule` refuses a declaration it cannot render (the TypeScript
/// backend gained a refusal channel), so every call site unwraps. A refusal HERE is a codegen
/// defect rather than an expectation: the vocabularies below declare nothing unrenderable.
let private emitTsModule (idl: Idl) (tags: string list) : string =
    match Gen.typescriptModule (checkedOf idl) tags with
    | Ok src -> src
    | Error e -> failwithf "TypeScript codegen rejected the vocabulary: %A" e

/// A node scaffolded as a TypeScript value literal against the spike vocabulary (Revision 252:
/// the emitter takes the vocabulary and refuses a value that does not fit it).
let private tsNodeValue (v: IdlValue) : string =
    match Gen.typescriptValue (checkedOf miniIdl) TNode v with
    | Ok src -> src
    | Error e -> failwithf "the TypeScript value emitter refused a node: %s" (CodegenError.describe e)

[<Tests>]
let tests =
    testList
        "Revision 316 — IDL inversion spike"
        [ testCase "authoring leg: every authored value encodes byte-identical to the canonical wire" (fun _ ->
              for name, value in cases do
                  match Encode.encode miniIdl value with
                  | Ok actual -> Expect.equal actual (wire name) (sprintf "byte mismatch encoding '%s'" name)
                  | Error m -> failtestf "encode failed for '%s': %s" name m)

          testCase "round-trip: decode(wire) re-encodes byte-identical (IDL drives both directions)" (fun _ ->
              for name, _ in cases do
                  let json = wire name

                  match Decode.decode miniIdl json with
                  | Error m -> failtestf "decode failed for '%s': %s" name m
                  | Ok v ->
                      match Encode.encode miniIdl v with
                      | Ok reencoded -> Expect.equal reencoded json (sprintf "round-trip byte mismatch for '%s'" name)
                      | Error m -> failtestf "re-encode failed for '%s': %s" name m)

          testCase "negative control diverges from its wire" (fun _ ->
              let name, mutated = negativeControl

              match Encode.encode miniIdl mutated with
              | Ok actual -> Expect.notEqual actual (wire name) "negative control unexpectedly matched"
              | Error m -> failtestf "negative control failed to encode: %s" m)

          testCase "drift guard: vendored snapshot matches the live corpus (when checked out)" (fun _ ->
              // Revision 86 realignment: the spike IDL now tracks the live 0.2.x corpus (Box
              // unification, bare-string TextSource, Metric source→value, Divider retired),
              // so every fixture is byte-exact-guarded again with NO exemptions.
              // Revision 130: an absent corpus FAILS with the paths tried and the remedy. It used to
              // skip by name, which is what every linked worktree of this repository got.
              match SiblingCorpus.resolve corpusFamily with
              | SiblingCorpus.NotAsked why -> skiptest why
              | SiblingCorpus.Absent why -> failtest why
              | SiblingCorpus.Found root ->
                  let dir = Path.Combine(root, corpusFamily)

                  for name, snapshot in expected do
                      let path = Path.Combine(dir, name + ".json")

                      if File.Exists path then
                          let live = File.ReadAllText(path).TrimEnd('\n', '\r', ' ', '\t')

                          Expect.equal
                              snapshot
                              live
                              (sprintf "vendored snapshot for '%s' has drifted from the live corpus" name)
                      else
                          failtestf "live corpus fixture missing for '%s' (%s)" name path)

          testCase
              "generics: one Binding<'T> def serves both float (Metric.source) and bool (Button.disabled)"
              (fun _ ->
                  // Both already round-trip above via metric-1 / btn-1; assert the single union
                  // definition really is parameterised (one case set, a type parameter).
                  let binding = miniIdl.Unions |> List.find (fun u -> u.Name = "Binding")
                  Expect.equal binding.Params [ "T" ] "Binding should have exactly one type parameter"

                  Expect.isTrue
                      (binding.Cases
                       |> List.exists (fun c -> c.Fields |> List.exists (fun f -> f.Type = TVar "T")))
                      "Binding's cases should reference the type parameter 'T")

          testCase "generics: a Binding<bool> field given a float value is rejected" (fun _ ->
              match Encode.encode miniIdl wrongElementType with
              | Ok _ -> failtest "expected the encoder to reject a type-mismatched generic instantiation"
              | Error _ -> ())

          testCase "type-generation leg emits F# source (incl. a generic Binding<'T>)" (fun _ ->
              // Revision 195 — the type emitter's channel carries its refusal now.
              let src =
                  match Gen.fsharpTypes (checkedOf miniIdl) with
                  | Ok s -> s
                  | Error e -> failtestf "type-gen refused the vocabulary: %A" e

              Expect.isGreaterThan src.Length 0 "type-gen produced empty source"
              // Revision 293 — ONE type emitter: every declaration is a member of the recursion
              // group, so a union may lead with `type` or join with `and`.
              let declares (name: string) =
                  System.Text.RegularExpressions.Regex.IsMatch(
                      src,
                      @"(?m)^(type|and)( \[<[^\]]*>\])* "
                      + System.Text.RegularExpressions.Regex.Escape name
                  )

              Expect.isTrue (declares "Binding<'T>") "type-gen should emit a generic Binding<'T>"

              for k in miniIdl.Kinds do
                  Expect.isTrue (src.Contains(k.Tag + "Spec")) (sprintf "missing generated spec for kind '%s'" k.Tag)

              for u in miniIdl.Unions do
                  Expect.isTrue (declares u.Name) (sprintf "missing generated union '%s'" u.Name))

          testCase "encoder rejects an authored field absent from the IDL" (fun _ ->
              let bogus = VNode("x", "Badge", [ "label", lit "Beta"; "bogus", VInt 1 ])

              match Encode.encode miniIdl bogus with
              | Ok _ -> failtest "expected the encoder to reject an unknown authored field"
              | Error _ -> ())

          // ---- Revision 317 increment 2: real code emission (compiled generator output) ----

          testCase "real code emission: the GENERATED encoder round-trips byte-identical" (fun _ ->
              // Construct values of the GENERATED types and encode via the GENERATED encoder
              // (not the interpreter) — proving the emitted F# compiles and is byte-correct.
              let heading: G.Node<unit> =
                  { Id = "heading-1"
                    Kind =
                      G.NodeKind.Heading
                          { Level = 2
                            Text = G.TextSource.Literal "Channel performance"
                            Variant = G.HeadingVariant.Standard }
                    Style = None }

              Expect.equal (G.encodeNode heading) (wire "heading-1") "generated encoder byte mismatch for heading-1"

              let badge: G.Node<unit> =
                  { Id = "badge-1"
                    Kind = G.NodeKind.Badge { Label = G.TextSource.Literal "Beta" }
                    Style =
                      Some
                          { Appearance = G.Appearance.Auto
                            Tone = G.ToneVariant.Info } }

              Expect.equal (G.encodeNode badge) (wire "badge-1") "generated encoder byte mismatch for badge-1"

              // Button — optionals + a generic Binding<bool> + an action.
              let button: G.Node<unit> =
                  { Id = "btn-1"
                    Kind =
                      G.NodeKind.Button
                          { Disabled = Some(G.Binding.State(false, "loading"))
                            Icon = Some "refresh"
                            Label = G.TextSource.Literal "Refresh"
                            OnClick = G.Action.Chain [] }
                    Style =
                      Some
                          { Appearance = G.Appearance.Solid
                            Tone = G.ToneVariant.Brand } }

              Expect.equal (G.encodeNode button) (wire "btn-1") "generated encoder byte mismatch for btn-1"

              // Box (role Group / Flex) — a list of nested nodes (Metric: generic Binding<float>
              // + optionals; Markdown).
              let metric: G.MetricSpec =
                  { Emphasis = G.Emphasis.Normal
                    Format = G.Format.Currency "GBP"
                    Icon = Some "trending-up"
                    Label = G.TextSource.Literal "Revenue"
                    Value = G.Binding.Static 1234.5
                    Subtext = Some(G.TextSource.Literal "vs last month")
                    Trend = Some(G.Binding.Static 0.07)
                    TrendFormat = Some(G.Format.Percent 1)
                    Weight = G.StyleWeight.Standard }

              let stack: G.Node<unit> =
                  { Id = "stack-1"
                    Kind =
                      G.NodeKind.Box
                          { Children =
                              [ { Id = "metric-1"
                                  Kind = G.NodeKind.Metric metric
                                  Style =
                                    Some
                                        { Appearance = G.Appearance.Auto
                                          Tone = G.ToneVariant.Brand } }
                                { Id = "markdown-1"
                                  Kind = G.NodeKind.Markdown { Text = G.TextSource.Literal "Updated hourly." }
                                  Style = None } ]
                            Heading = None
                            Layout = G.LayoutMode.Flex(G.Orientation.Vertical, false)
                            Role = G.BoxRole.Group }
                    Style = None }

              Expect.equal (G.encodeNode stack) (wire "stack-1") "generated encoder byte mismatch for stack-1")

          testCase "real code emission: the generator still reproduces the committed MiniGenerated.fs" (fun _ ->
              let generated =
                  match Gen.fsharpModule "Fuaran.Core.Tests.MiniGenerated" (checkedOf miniIdl) generatedKinds with
                  | Ok s -> s
                  | Error e -> failtestf "codegen rejected the spike vocabulary: %A" e

              let path = Snapshots.repoFile miniGeneratedFile

              // Regeneration escape hatch: FUARAN_REGEN=1
              // rewrites the committed file instead of asserting, so a deliberate
              // generator change is a one-command update, not a hand-edit of
              // generated code.
              Approval.write Approval.Regen Approval.Regenerated.Mini path generated |> ignore
              requireOnDisk miniGeneratedFile path

              // BYTE-FOR-BYTE (D30). The committed artefact must be exactly what the
              // generator emits — not merely the same modulo whitespace. The normaliser
              // this replaced stripped every whitespace character before comparing, so an
              // emission differing only in line endings or spacing was equal to it, and
              // that insensitivity is why a carriage-return bake in a generated artefact
              // reached a downstream consumer before anything here noticed. A
              // formatting-only generator change is now red until the artefact is
              // regenerated and committed — the same discipline the law-vector corpus
              // already applies to its committed vectors.
              Expect.equal
                  generated
                  (File.ReadAllText path)
                  ("the generator no longer reproduces MiniGenerated.fs byte-for-byte — regenerate it with: "
                   + regenerate))

          testCase "snapshot store: the committed spike.json IS what the store renders (byte-for-byte)" (fun _ ->
              // D30's third artefact. The two guards above cover the generated F# modules;
              // this one covers the golden map the SAME `render generated` command writes,
              // which nothing byte-compared until now: the legs above it read this file
              // through `loadPaired`, which parses it and compares only the wire STRINGS it
              // holds — so its own key order, indentation and line endings were unpinned, and
              // a regeneration that reformatted it left every one of those legs green.
              //
              // Distinct from the freshness the authoring leg already proves. That leg asks
              // whether each recorded wire string is still what the encoder produces; this one
              // asks whether the FILE is still what the store writes. A rendering change — a
              // sort order, an indentation width, `Environment.NewLine` — leaves every string
              // true and the file stale, which is the same pair `LawVectorTests` keeps.
              let path = Snapshots.mapFile "spike"

              Approval.write Approval.Regen Approval.Regenerated.Spike path (Snapshots.render "spike" miniIdl cases)
              |> ignore

              requireOnDisk "snapshots/spike.json" path

              Expect.equal
                  (Snapshots.render "spike" miniIdl cases)
                  (File.ReadAllText path)
                  ("the committed snapshots/spike.json is not what the store renders byte-for-byte — regenerate it with: "
                   + regenerate))

          // ---- Revision 317 increment 5: the Core witness-record leg ----

          testCase "witness leg: the generated NodeWitness drives Fuaran.Core.Tree over generated nodes" (fun _ ->
              // The generated `nodeWitness` lets a generic Core operation (here Tree.ids,
              // the preorder id walk) traverse generated nodes with no UI dependency —
              // proving the generated structural layer plugs into the Core spine.
              let metric: G.MetricSpec =
                  { Emphasis = G.Emphasis.Normal
                    Format = G.Format.Currency "GBP"
                    Icon = Some "trending-up"
                    Label = G.TextSource.Literal "Revenue"
                    Value = G.Binding.Static 1234.5
                    Subtext = Some(G.TextSource.Literal "vs last month")
                    Trend = Some(G.Binding.Static 0.07)
                    TrendFormat = Some(G.Format.Percent 1)
                    Weight = G.StyleWeight.Standard }

              let card: G.Node<unit> =
                  { Id = "card-1"
                    Kind =
                      G.NodeKind.Box
                          { Children =
                              [ { Id = "metric-1"
                                  Kind = G.NodeKind.Metric metric
                                  Style =
                                    Some
                                        { Appearance = G.Appearance.Auto
                                          Tone = G.ToneVariant.Brand } } ]
                            Heading = Some(G.TextSource.Literal "Insights")
                            Layout = G.LayoutMode.Flex(G.Orientation.Vertical, false)
                            Role = G.BoxRole.Section }
                    Style = None }

              let w = G.nodeWitness

              Expect.equal (w.KindTag card) "Box" "witness KindTag reads the node's kind"
              Expect.equal (Fuaran.Core.Tree.ids w card) [ "card-1"; "metric-1" ] "preorder ids via witness Children"

              // A leaf kind (no node-bearing fields) reports no children.
              let leaf: G.Node<unit> =
                  { Id = "markdown-1"
                    Kind = G.NodeKind.Markdown { Text = G.TextSource.Literal "x" }
                    Style = None }

              Expect.isEmpty (w.Children leaf) "a leaf kind has no structural children"

              // ReplaceChildren round-trips through the structural-edit seam.
              let cleared = w.ReplaceChildren card []
              Expect.isEmpty (w.Children cleared) "ReplaceChildren [] clears the child list"
              Expect.equal (Fuaran.Core.Tree.ids w cleared) [ "card-1" ] "cleared card has no descendants")

          testCase
              "validator scaffold: the generated runValidator runs a domain RuleFamily over generated nodes"
              (fun _ ->
                  // Rule CONTENT stays domain-side (Core.Validator's whole design); the
                  // generated scaffold + witness do the traversal. A trivial domain rule:
                  // flag any node whose Id is empty.
                  let noEmptyId =
                      Validator.perNode "GEN001" (fun w n ->
                          if w.Id n = "" then
                              [ { Code = "GEN001"
                                  Severity = Severity.Error
                                  Message = "empty id"
                                  Node = Some(w.Id n)
                                  Family = ""
                                  Related = [] } ]
                          else
                              [])

                  let reg =
                      Validator.ofFamilies [ noEmptyId ]
                      |> Result.defaultWith (fun e -> failwithf "registry: %A" e)

                  let tree: G.Node<unit> =
                      { Id = "root"
                        Kind =
                          G.NodeKind.Box
                              { Children =
                                  [ { Id = ""
                                      Kind = G.NodeKind.Markdown { Text = G.TextSource.Literal "x" }
                                      Style = None } ]
                                Heading = None
                                Layout = G.LayoutMode.Flex(G.Orientation.Vertical, false)
                                Role = G.BoxRole.Group }
                        Style = None }

                  let defects = G.runValidator reg tree
                  Expect.equal (List.length defects) 1 "one empty-id defect found via the generated scaffold"
                  Expect.equal defects[0].Code "GEN001" "the registered domain rule fired"

                  // A clean tree yields no defects.
                  let clean: G.Node<unit> =
                      { Id = "root"
                        Kind = G.NodeKind.Markdown { Text = G.TextSource.Literal "ok" }
                        Style = None }

                  Expect.isEmpty (G.runValidator reg clean) "no defects over a clean generated tree")

          // ---- Revision 317 increment 7: the IDL-declared-defaults leg ----

          testCase "defaults leg: generated smart constructors fill IDL-declared defaults" (fun _ ->
              // mkHeading takes only required-without-default fields; `variant` is
              // filled from the IDL default (HeadingVariant.Standard).
              let h = G.mkHeading "h1" 2 (G.TextSource.Literal "Title")

              match h.Kind with
              | G.NodeKind.Heading s ->
                  Expect.equal s.Variant G.HeadingVariant.Standard "variant defaulted to Standard"
              | _ -> failtest "expected a Heading"

              // mkButton: the two optionals default to None.
              let b = G.mkButton "b1" (G.TextSource.Literal "Go") (G.Action.Chain [])

              match b.Kind with
              | G.NodeKind.Button s ->
                  Expect.isNone s.Disabled "optional disabled defaults to None"
                  Expect.isNone s.Icon "optional icon defaults to None"
              | _ -> failtest "expected a Button"

              // mkBox: heading defaults to None; role is filled from its IDL-declared default
              // (Group); children and layout are parameters.
              let st = G.mkBox "s1" [ h ] (G.LayoutMode.Flex(G.Orientation.Vertical, false))

              match st.Kind with
              | G.NodeKind.Box s ->
                  Expect.equal s.Role G.BoxRole.Group "role defaulted to Group"
                  Expect.isNone s.Heading "optional heading defaults to None"
                  Expect.equal (List.length s.Children) 1 "children passed through"
              | _ -> failtest "expected a Box"

              // The default-applied node still encodes byte-identical to the hand-authored wire.
              Expect.equal
                  (G.encodeNode (G.mkHeading "heading-1" 2 (G.TextSource.Literal "Channel performance")))
                  (wire "heading-1")
                  "smart-constructed heading encodes byte-identical to the corpus")

          // ---- Revision 317 increment 4: the schema.json leg (third §11 mirror) ----

          testCase "schema.json leg: the IDL emits a well-formed JSON Schema for every kind/union/enum" (fun _ ->
              // Revision 195 — the schema leg's channel carries its refusal now.
              let schema =
                  match Gen.jsonSchema (checkedOf miniIdl) with
                  | Ok s -> s
                  | Error e -> failtestf "the schema leg refused the vocabulary: %A" e

              match Fuaran.Core.Json.parse schema with
              | Error m -> failtestf "emitted schema is not valid JSON: %s" m
              | Ok _ -> ()

              Expect.isTrue (schema.Contains "json-schema.org/draft/2020-12") "schema should declare Draft 2020-12"
              Expect.isTrue (schema.Contains "\"$defs\"") "schema should have a $defs section"

              for k in miniIdl.Kinds do
                  Expect.isTrue
                      (schema.Contains("\"" + k.Tag + "\""))
                      (sprintf "schema missing a def for kind '%s'" k.Tag)

              // Revision 1068 — a GENERIC union has no bare definition any more: it is
              // emitted once per INSTANTIATED type argument (`Binding_str`,
              // `Binding_float`), because `Binding<float>` and `Binding<int>` are
              // different wire shapes and one erased definition could state neither.
              // An unparameterised union is unchanged and keeps its own name.
              for u in miniIdl.Unions do
                  let expected =
                      if List.isEmpty u.Params then
                          "\"" + u.Name + "\""
                      else
                          "\"" + u.Name + "_"

                  Expect.isTrue (schema.Contains expected) (sprintf "schema missing a def for union '%s'" u.Name))

          // ---- Revision 317 increment 8: the SECOND BACKEND (TypeScript) ----

          testCase "second backend: the generated TypeScript encoder is byte-identical to F# over the corpus" (fun _ ->
              // Generate an independent host's encoder from the SAME IDL, run it under
              // node over the 8 fixtures, and assert each wire string equals the vendored
              // corpus (== the F# generated encoder's output). This is the cross-host
              // byte-identity that underwrites cross-host attestation (Revision 320).
              let tsModule = emitTsModule miniIdl generatedKinds

              let fixturesJs =
                  cases
                  |> List.map (fun (name, v) -> sprintf "  [\"%s\", %s]," name (tsNodeValue v))
                  |> String.concat "\n"

              let harness =
                  tsModule
                  + "\n\nconst __fixtures = [\n"
                  + fixturesJs
                  + "\n];\n"
                  + "for (const [name, node] of __fixtures) { console.log(name + '\\u0001' + encodeNode(node)); }\n"

              let tmp =
                  Path.Combine(Path.GetTempPath(), sprintf "fuaran-ts-backend-%s.mjs" (Guid.NewGuid().ToString("N")))

              File.WriteAllText(tmp, harness)

              try
                  match ChildProcess.run (ChildProcess.command "node" ("\"" + tmp + "\"")) with
                  | Error _ -> skiptest "node not on PATH — TS-backend byte-identity check skipped"
                  | Ok p ->
                      let stdout = p.Stdout
                      let stderr = p.Stderr

                      if p.Exit <> 0 then
                          failtestf "node failed running the generated TS encoder: %s" stderr

                      let got =
                          stdout.Replace("\r\n", "\n").Split('\n')
                          |> Array.filter (fun l -> l <> "")
                          |> Array.map (fun l ->
                              let parts = l.Split('')
                              parts[0], parts[1])
                          |> Map.ofArray

                      for name, expectedWire in expected do
                          match Map.tryFind name got with
                          | Some actual ->
                              Expect.equal actual expectedWire (sprintf "TS-backend wire mismatch for '%s'" name)
                          | None -> failtestf "TS backend produced no output for '%s'" name
              finally
                  try
                      File.Delete tmp
                  with _ ->
                      ())

          // ---- Revision 672 task 4: the TS backend's DECODER ----

          testCase "second backend: the generated TypeScript decoder round-trips the corpus" (fun _ ->
              // The same gate the F# decoder passes, run on the independent host:
              // `decodeNode >> encodeNode` must be byte-identical. Doing it on both
              // backends is what makes the saving multiply across hosts rather than
              // accruing only to F#, and it re-proves cross-host byte-identity from
              // the decode side (Revision 320's attestation rests on both directions).
              let tsModule = emitTsModule miniIdl generatedKinds

              let jsStr (s: string) = Text.Json.JsonSerializer.Serialize s

              let wireJs =
                  expected
                  |> List.map (fun (name, w) -> sprintf "  [%s, %s]," (jsStr name) (jsStr w))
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
                  Path.Combine(Path.GetTempPath(), sprintf "fuaran-ts-decode-%s.mjs" (Guid.NewGuid().ToString("N")))

              File.WriteAllText(tmp, harness)

              try
                  match ChildProcess.run (ChildProcess.command "node" ("\"" + tmp + "\"")) with
                  | Error _ -> skiptest "node not on PATH — TS-backend decode round-trip skipped"
                  | Ok p ->
                      let stdout = p.Stdout
                      let stderr = p.Stderr

                      if p.Exit <> 0 then
                          failtestf "node failed running the generated TS decoder: %s" stderr

                      let got =
                          stdout.Replace("\r\n", "\n").Split('\n')
                          |> Array.filter (fun l -> l <> "")
                          |> Array.map (fun l ->
                              let parts = l.Split('')
                              parts[0], parts[1])
                          |> Map.ofArray

                      for name, expectedWire in expected do
                          match Map.tryFind name got with
                          | Some actual ->
                              Expect.equal
                                  actual
                                  expectedWire
                                  (sprintf "TS decodeNode >> encodeNode is not the identity for '%s'" name)
                          | None -> failtestf "TS backend produced no output for '%s'" name
              finally
                  try
                      File.Delete tmp
                  with _ ->
                      ())

          // ---- Revision 317: GENERATIVE cross-host conformance ----

          testCase "generative conformance: F# and TypeScript agree on 500 generated vectors" (fun _ ->
              // The fixed corpus proves the hosts agree on the shapes someone
              // thought to write down. This closes the other half: deterministic
              // vectors generated FROM the IDL, encoded by the F# interpreter and
              // by the independent TypeScript backend under node, asserted
              // byte-identical.
              //
              // The pools are adversarial where hosts actually diverge — string
              // escaping and float formatting — so this reaches shapes the corpus
              // does not contain: control characters, surrogate pairs, whole-valued
              // floats, empty collections, and both sides of every presence rule.
              let vectors =
                  match Sample.trySampleNodes miniIdl generatedKinds 20260726 500 with
                  | Ok vs -> vs
                  | Error r -> failtestf "the sampler refused: %s" r.Describe

              Expect.equal (List.length vectors) 500 "the sampler produced the requested vectors"

              let fsharpWire =
                  vectors
                  |> List.mapi (fun i v ->
                      match Encode.encode miniIdl v with
                      | Ok w -> w
                      | Error m -> failtestf "F# encode failed on vector %d: %s" i m)

              let tsModule = emitTsModule miniIdl generatedKinds

              let vectorsJs =
                  vectors
                  |> List.mapi (fun i v -> sprintf "  [%d, %s]," i (tsNodeValue v))
                  |> String.concat "\n"

              let harness =
                  tsModule
                  + "\n\nconst __vectors = [\n"
                  + vectorsJs
                  + "\n];\n"
                  // Fault-isolate per vector: one bad vector must not lose the other
                  // 199, and the index has to survive into the report.
                  + "for (const [i, node] of __vectors) {
"
                  + "  try { console.log(i + '\u0001' + encodeNode(node)); }
"
                  + "  catch (e) { console.log(i + '\u0001' + 'TS-THREW: ' + (e && e.message ? e.message : e)); }
"
                  + "}
"

              let tmp =
                  Path.Combine(Path.GetTempPath(), sprintf "fuaran-generative-%s.mjs" (Guid.NewGuid().ToString("N")))

              File.WriteAllText(tmp, harness)

              try
                  match ChildProcess.run (ChildProcess.command "node" ("\"" + tmp + "\"")) with
                  | Error _ -> skiptest "node not on PATH — generative cross-host conformance skipped"
                  | Ok p ->
                      let stdout = p.Stdout
                      let stderr = p.Stderr

                      if p.Exit <> 0 then
                          failtestf "node failed running the generative harness: %s" stderr

                      let got =
                          stdout.Replace("\r\n", "\n").Split('\n')
                          |> Array.filter (fun l -> l <> "")
                          |> Array.map (fun l ->
                              let parts = l.Split('')
                              int parts[0], parts[1])
                          |> Map.ofArray

                      // Report the FIRST divergence with its index, so a failing
                      // vector reproduces from (seed, index) alone.
                      let divergence =
                          fsharpWire
                          |> List.mapi (fun i w -> i, w)
                          |> List.tryPick (fun (i, w) ->
                              match Map.tryFind i got with
                              | None -> Some(i, w, "(no TS output)")
                              | Some actual when actual <> w -> Some(i, w, actual)
                              | Some _ -> None)

                      match divergence with
                      | None -> ()
                      | Some(i, fs, ts) ->
                          failtestf "cross-host divergence at vector %d (seed 20260726)\n  F#: %s\n  TS: %s" i fs ts
              finally
                  try
                      File.Delete tmp
                  with _ ->
                      ())

          // ---- Revision 317 syntax-tree-emission leg + Revision 321 trust boundary ----

          testCase
              "scaffold injection-safety (F#): a hostile wire string cannot break out of the generated literal"
              (fun _ ->
                  // Emit the hostile node as F# value-source, drop it into the generated
                  // module, run it under fsi. If the payload broke out it would either fail
                  // to compile (fsi exit != 0) or execute `PWNED()` (output diverges) — the
                  // escaped literal makes it inert data, so the wire == the trusted encoder.
                  let valueSrc =
                      match Gen.fsharpValue (checkedOf miniIdl) TNode hostileNode with
                      | Ok s -> s
                      | Error e -> failtestf "fsharpValue rejected the node: %s" (CodegenError.describe e)

                  let decls =
                      match Gen.fsharpModule "Scaffold" (checkedOf miniIdl) generatedKinds with
                      | Ok m -> m.Replace("module Scaffold\n", "")
                      | Error e -> failtestf "codegen rejected the spike vocabulary: %A" e

                  let dllRef (name: string) =
                      "#r @\"" + Path.Combine(AppContext.BaseDirectory, name) + "\"\n"

                  // The generated module references Wire (Canon/JVal) + Tree (NodeWitness)
                  // + Validator (the runValidator scaffold).
                  let fsx =
                      dllRef "Fuaran.Core.Text.dll"
                      + dllRef "Fuaran.Core.Wire.dll"
                      + dllRef "Fuaran.Core.Tree.dll"
                      + dllRef "Fuaran.Core.Validator.dll"
                      + decls
                      // Revision 689 — the spike IDL now carries `'Msg`-producing handlers, so the
                      // generated `Node` is generic. The scaffold instantiates it; the injection
                      // question this test asks is about the emitted STRING literals, not `'Msg`.
                      // Revision 384 — the scaffold is a `Result`, `Ok` of the construction.
                      + "\n\nlet __scaffolded: Node<unit> = match "
                      + valueSrc
                      + " with Ok n -> n | Error e -> failwithf \"refused: %A\" e"
                      + "\nprintfn \"%s\" (encodeNode __scaffolded)\n"

                  let path =
                      Path.Combine(Path.GetTempPath(), sprintf "fuaran-scaffold-%s.fsx" (Guid.NewGuid().ToString("N")))

                  File.WriteAllText(path, fsx)

                  try
                      match ChildProcess.run (ChildProcess.command "dotnet" ("fsi \"" + path + "\"")) with
                      | Error _ -> skiptest "dotnet not on PATH — F# scaffold injection-safety check skipped"
                      | Ok p ->
                          let stdout = p.Stdout
                          let stderr = p.Stderr

                          // Proof of no-breakout: the source compiles/parses (exit 0) AND the
                          // wire equals the trusted encoder — a breakout would invalidate the
                          // source (non-zero exit) or alter the output. The payload's "PWNED()"
                          // text appears ONLY as escaped data inside the wire string.
                          if p.Exit <> 0 then
                              failtestf "fsi failed to compile the scaffolded source (possible breakout): %s" stderr

                          Expect.equal
                              (stdout.Replace("\r\n", "\n").Trim())
                              trustedWire.Value
                              "scaffolded F# wire equals the trusted encoder output (payload stayed inert data)"
                  finally
                      try
                          File.Delete path
                      with _ ->
                          ())

          testCase
              "scaffold injection-safety (TS): a hostile wire string cannot break out of the generated literal"
              (fun _ ->
                  let valueSrc = tsNodeValue hostileNode
                  let tsModule = emitTsModule miniIdl generatedKinds

                  let harness = tsModule + "\n\nconsole.log(encodeNode(" + valueSrc + "));\n"

                  let path =
                      Path.Combine(Path.GetTempPath(), sprintf "fuaran-scaffold-%s.mjs" (Guid.NewGuid().ToString("N")))

                  File.WriteAllText(path, harness)

                  try
                      match ChildProcess.run (ChildProcess.command "node" ("\"" + path + "\"")) with
                      | Error _ -> skiptest "node not on PATH — TS scaffold injection-safety check skipped"
                      | Ok p ->
                          let stdout = p.Stdout
                          let stderr = p.Stderr

                          // Proof of no-breakout: the source compiles/parses (exit 0) AND the
                          // wire equals the trusted encoder — a breakout would invalidate the
                          // source (non-zero exit) or alter the output. The payload's "PWNED()"
                          // text appears ONLY as escaped data inside the wire string.
                          if p.Exit <> 0 then
                              failtestf "node failed running the scaffolded TS (possible breakout): %s" stderr

                          Expect.equal
                              (stdout.Replace("\r\n", "\n").Trim())
                              trustedWire.Value
                              "scaffolded TS wire equals the trusted encoder output (payload stayed inert data)"
                  finally
                      try
                          File.Delete path
                      with _ ->
                          ())

          testCase "scaffold rejects an unsupported value rather than mis-emitting" (fun _ ->
              // The syntax-tree-emission contract: error, never silently mangle. A value
              // whose shape doesn't match the IDL type is rejected.
              match Gen.fsharpValue (checkedOf miniIdl) TStr (VInt 7) with
              | Error _ -> ()
              | Ok s -> failtestf "expected a rejection, got '%s'" s)

          testCase "provenance stamp records the source wire hash + actor + the holes trust-split invariant" (fun _ ->
              let header = Gen.provenanceHeader "//" "abc123" "agent:claude@4.8"
              Expect.stringContains header "abc123" "carries the source wire hash"
              Expect.stringContains header "agent:claude@4.8" "carries the typed actor"
              Expect.stringContains header "INERT" "states generated code is inert structure"
              Expect.stringContains header "human-bound" "states behaviour is human-bound (holes)") ]


// ---------------------------------------------------------------------------
// Revision 252 — a vocabulary that is not the UI's, through every leg.
//
// A trip holds bags, a bag holds items and nested bags. It carries what the UI
// vocabulary never exercised together: a hosted slot with a declared wire form and
// format, a wire-mapped enum whose wire strings are not F# identifiers, a record
// with an omit-at-default member, an omit-at-default union, an optional field, and
// a host-only closure. The cases hold the two generated hosts to the same verdict on
// every sampled document, and the scaffold legs to compiling, default-filled output.
// ---------------------------------------------------------------------------

module private SecondVocabulary =

    let field name ty opt : IdlField =
        { Name = name
          Type = ty
          Opt = opt
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = Annotations.Empty }

    let kind tag fields : IdlKind =
        { Tag = tag
          Category = "trip"
          Fields = fields
          Annotations = Annotations.Empty }

    /// A date carried by the host as `System.DateOnly` and on the wire as `yyyy-MM-dd`.
    let date: HostedCodec =
        { Refusal = Fuaran.Core.Idl.HostedRefusal.Sentence
          FSharp = "System.DateOnly"
          Encode =
            "(fun (d: System.DateOnly) -> JStr(d.ToString(\"yyyy-MM-dd\", System.Globalization.CultureInfo.InvariantCulture)))"
          Decode =
            "(fun (j: JVal) -> match j with JStr s -> (match System.DateOnly.TryParseExact(s, \"yyyy-MM-dd\", System.Globalization.CultureInfo.InvariantCulture, System.Globalization.DateTimeStyles.None) with | true, d -> Ok d | _ -> Error \"not a date\") | _ -> Error \"expected a string\")"
          Wire = Some TStr
          Format = Some HostedFormat.Date }

    let idl: Idl =
        { Kinds =
            [ kind
                  "Trip"
                  [ field "title" TStr Required
                    field "departs" (THosted date) Required
                    field "nights" TInt Required
                    field "notes" TStr Optional
                    field "bags" (TList TNode) Required ]
              kind
                  "Bag"
                  [ field "label" TStr Required
                    field "capacityLitres" TFloat Required
                    field "contents" (TList TNode) Required ]
              kind
                  "Item"
                  [ field "name" TStr Required
                    field "quantity" TInt (OmitDefault(VInt 1))
                    field "category" (TEnum "Category") Required
                    field "status" (TUnion("Status", [])) (OmitDefault(VUnion("Unpacked", [])))
                    field "weight" (TRecord("Weight", [])) Optional
                    field
                        "onPacked"
                        (TFn
                            { FSharp = "unit -> unit"
                              TypeScript = "() => void"
                              Placeholder = "ignore" })
                        HostOnly ] ]
          Unions =
            [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                Name = "Status"
                Params = []
                Cases =
                  [ { Hosted = None
                      Tag = "Unpacked"
                      Fields = []
                      Annotations = Annotations.Empty }
                    { Hosted = None
                      Tag = "Packed"
                      Fields = []
                      Annotations = Annotations.Empty }
                    { Hosted = None
                      Tag = "Borrowed"
                      Fields = [ field "lender" TStr Required ]
                      Annotations = Annotations.Empty } ]
                Annotations = Annotations.Empty
                Discrimination = UnionDiscrimination.Tagged } ]
          Enums =
            [ Declare.enumWith "Category" [ "Clothing", "clothing"; "Documents", "documents"; "FirstAid", "first-aid" ] ]
          Records =
            [ { Name = "Weight"
                Params = []
                Fields =
                  [ field "grams" TInt Required
                    field "approximate" TBool (OmitDefault(VBool false)) ]
                Annotations = Annotations.Empty
                Inline = false } ]
          Defaults = []
          NodeFields = []
          Ops = []
          Wire = WireShape.Default
          Harden = HardenPolicy.Undeclared
          Contracts = [] }

    let tags = [ "Trip"; "Bag"; "Item" ]

    /// The documents both hosts are held to: the sampler's draw, rendered by the interpreter.
    let documents =
        (match Sample.trySampleNodes idl tags 20260926 300 with
         | Ok vs -> vs
         | Error r -> failwithf "the sampler refused: %s" r.Describe)
        |> List.map (fun v ->
            match Encode.encode idl v with
            | Ok w -> w
            | Error m -> failwithf "the interpreter refused a sampled node: %s" m)

    /// Wire strings the hosted slot must REFUSE in every leg: not a calendar day, not a
    /// date at all, and a value the sampler drew for an undeclared slot before Revision 252.
    let refusedDeparts = [ "2026-02-30"; "tab\there"; "2026-1-3" ]

    let tripWith (departs: string) =
        sprintf
            "{\"id\":\"t\",\"kind\":{\"$type\":\"Trip\",\"bags\":[],\"departs\":%s,\"nights\":1,\"title\":\"x\"}}"
            (Canonical.write Rendering.CrossHost (JStr departs))

    let authoredItem =
        VNode(
            "item-1",
            "Item",
            [ "name", VStr "Plasters"
              "category", VEnum "first-aid"
              "weight", VRecord [ "grams", VInt 30 ] ]
        )

    let authoredTrip =
        VNode(
            "trip-1",
            "Trip",
            [ "title", VStr "Walking \"the\" way"
              "departs", VJson(JStr "2026-10-03")
              "nights", VInt 7
              "bags",
              VList
                  [ VNode(
                        "bag-1",
                        "Bag",
                        [ "label", VStr "Rucksack"
                          "capacityLitres", VFloat 45.5
                          "contents", VList [ authoredItem ] ]
                    ) ] ]
        )

    /// Run a process over a script file; `None` when the tool is not on PATH.
    let run (tool: string) (args: string) : (int * string * string) option =
        match ChildProcess.run (ChildProcess.command tool args) with
        | Error _ -> None
        | Ok p ->
            let stdout = p.Stdout
            let stderr = p.Stderr
            Some(p.Exit, stdout.Replace("\r\n", "\n"), stderr)

    let withTemp (ext: string) (text: string) (f: string -> 'a) : 'a =
        let path =
            Path.Combine(Path.GetTempPath(), sprintf "fuaran-252-%s%s" (Guid.NewGuid().ToString("N")) ext)

        File.WriteAllText(path, text)

        try
            f path
        finally
            try
                File.Delete path
            with _ ->
                ()

    /// One line per document: `ok\t<re-encoded>` or `err\t<code>\t<path as JSON>`.
    let lines (stdout: string) =
        stdout.Split('\n') |> Array.filter (fun l -> l <> "") |> Array.toList

    /// Revision 337 — the refusal line a host must print for a document: the interpreter's code and
    /// path (`Decode.decodeDetailed`), which both generated hosts are held to.
    let refusalLine (doc: string) : string =
        match Decode.decodeDetailed idl doc with
        | Ok _ -> failwithf "the interpreter accepted a document the hosts must refuse: %s" doc
        | Error e ->
            "err\t"
            + DecodeError.codeName e.Code
            + "\t"
            + Canonical.write Rendering.CrossHost (DecodePath.toJson e.Path)

    /// The refusal lines for the three refused departures.
    let refusedLines () =
        refusedDeparts |> List.map (tripWith >> refusalLine)

[<Tests>]
let secondVocabularyTests =
    testList
        "Revision 252 · a vocabulary that is not the UI's"
        [ testCase "the vocabulary's hosted wire form is well-formed, and a malformed one is reported" (fun _ ->
              Expect.isEmpty (Declare.hostedWireErrors SecondVocabulary.idl) "the declared form is well-formed"

              let bad (h: HostedCodec) =
                  { SecondVocabulary.idl with
                      Kinds =
                          [ SecondVocabulary.kind "Trip" [ SecondVocabulary.field "departs" (THosted h) Required ] ] }
                  |> Declare.hostedWireErrors

              // Revision 391: an unknown format is unrepresentable — `HostedCodec.Format` is the closed
              // `HostedFormat` — so the artifact reader refuses its NAME, where the declaration check
              // reported it before. The document is the vocabulary's own, with one format re-spelled.
              let rendered = Artifact.render SecondVocabulary.idl

              Expect.stringContains rendered "\"format\": \"date\"" "the vocabulary renders its format by name"

              match Artifact.parseDetailed (rendered.Replace("\"format\": \"date\"", "\"format\": \"postcode\"")) with
              | Error [ e ] ->
                  Expect.equal e.Code DecodeCode.UnknownTag "an unknown format name is an unknown tag"
                  Expect.equal (List.last e.Path) (PathSegment.Key "format") "at the format"
              | Error es -> failtestf "one refusal, at the format: %A" es
              | Ok _ -> failtest "the reader admitted an unknown format"

              Expect.hasLength
                  (bad
                      { SecondVocabulary.date with
                          Wire = Some TInt })
                  1
                  "a format on a non-string wire"

              Expect.hasLength
                  (bad
                      { SecondVocabulary.date with
                          Wire = Some TJson
                          Format = None })
                  1
                  "an erased wire form")

          testCase "every sampled document decodes and re-encodes byte-identically in the interpreter" (fun _ ->
              for i, w in List.indexed SecondVocabulary.documents do
                  match Decode.decode SecondVocabulary.idl w with
                  | Ok v -> Expect.equal (Encode.encode SecondVocabulary.idl v) (Ok w) (sprintf "document %d" i)
                  | Error m -> failtestf "document %d refused: %s (%s)" i m w

              for d in SecondVocabulary.refusedDeparts do
                  Expect.isError
                      (Decode.decode SecondVocabulary.idl (SecondVocabulary.tripWith d))
                      (sprintf "the interpreter refuses departs %A" d))

          testCase "the schema states the hosted slot's wire form and format" (fun _ ->
              match Gen.jsonSchema (checkedOf SecondVocabulary.idl) with
              | Error e -> failtestf "schema: %s" (CodegenError.describe e)
              | Ok s -> Expect.stringContains s "\"format\":\"date\"" "the format is stated")

          testCase "the generated TypeScript host accepts and round-trips exactly what the interpreter does" (fun _ ->
              let tsModule =
                  match Gen.typescriptModule (checkedOf SecondVocabulary.idl) SecondVocabulary.tags with
                  | Ok m -> m
                  | Error e -> failtestf "TS codegen: %s" (CodegenError.describe e)

              let docs =
                  SecondVocabulary.documents
                  @ (SecondVocabulary.refusedDeparts |> List.map SecondVocabulary.tripWith)

              let harness =
                  tsModule
                  + "\n\nconst __docs = "
                  + Canonical.write Rendering.CrossHost (JArr(docs |> List.map JStr))
                  + ";\nfor (const d of __docs) { const r = decodeNode(d); console.log(r.ok ? 'ok\\t' + encodeNode(r.value) : 'err\\t' + r.error.code + '\\t' + JSON.stringify(r.error.path)); }\n"

              SecondVocabulary.withTemp ".mjs" harness (fun path ->
                  match SecondVocabulary.run "node" ("\"" + path + "\"") with
                  | None -> skiptest "node not on PATH"
                  | Some(code, _, stderr) when code <> 0 -> failtestf "node failed: %s" stderr
                  | Some(_, stdout, _) ->
                      let got = SecondVocabulary.lines stdout

                      // Revision 337 — refused with the interpreter's code and path, not only refused.
                      let expected =
                          (SecondVocabulary.documents |> List.map (fun w -> "ok\t" + w))
                          @ SecondVocabulary.refusedLines ()

                      Expect.equal
                          got
                          expected
                          "300 documents identical, the three refusals refused with the interpreter's code and path"))

          testCase
              "the generated F# host agrees with it, compiles with wire equality, and scaffolds the authored trip"
              (fun _ ->
                  let decls =
                      match
                          Gen.fsharpModule "SecondVocabulary" (checkedOf SecondVocabulary.idl) SecondVocabulary.tags
                      with
                      | Ok m -> m.Replace("module SecondVocabulary\n", "")
                      | Error e -> failtestf "F# codegen: %s" (CodegenError.describe e)

                  Expect.stringContains
                      decls
                      "[<CustomEquality; NoComparison>] ItemSpec"
                      "the host-only spec takes wire equality"

                  let tripSrc =
                      match Gen.fsharpValue (checkedOf SecondVocabulary.idl) TNode SecondVocabulary.authoredTrip with
                      | Ok s -> s
                      | Error e -> failtestf "fsharpValue: %s" (CodegenError.describe e)

                  Expect.stringContains tripSrc "Category.FirstAid" "an enum literal by its host case"

                  Expect.stringContains
                      tripSrc
                      "Weight = Some({ Grams = 30; Approximate = false })"
                      "a record, defaults filled"

                  let expectedTrip =
                      match Encode.encode SecondVocabulary.idl SecondVocabulary.authoredTrip with
                      | Ok w -> w
                      | Error m -> failtestf "interpreter: %s" m

                  let docs =
                      SecondVocabulary.documents
                      @ (SecondVocabulary.refusedDeparts |> List.map SecondVocabulary.tripWith)

                  let dllRef (name: string) =
                      "#r @\"" + Path.Combine(AppContext.BaseDirectory, name) + "\"\n"

                  let fsx =
                      dllRef "Fuaran.Core.Text.dll"
                      + dllRef "Fuaran.Core.Wire.dll"
                      + dllRef "Fuaran.Core.Tree.dll"
                      + dllRef "Fuaran.Core.Validator.dll"
                      + decls
                      + "\n\nlet __docs : string list = "
                      + "[ "
                      + (docs
                         |> List.map (fun d -> "\"" + d.Replace("\\", "\\\\").Replace("\"", "\\\"") + "\"")
                         |> String.concat "; ")
                      + " ]\n"
                      + "for d in __docs do\n"
                      + "    match decodeNode d with\n"
                      + "    | Ok n -> printfn \"ok\\t%s\" (encodeNode n)\n"
                      + "    | Error e -> printfn \"err\\t%s\\t%s\" (DecodeError.codeName e.Code) (Canonical.write Rendering.CrossHost (DecodePath.toJson e.Path))\n"
                      // Revision 384 — the scaffold is a `Result`; the trip's hosted `departs` is
                      // decoded by the slot's own codec ahead of the construction.
                      + "let __trip : Node = match "
                      + tripSrc
                      + " with Ok n -> n | Error e -> failwithf \"refused: %A\" e"
                      + "\nprintfn \"trip\\t%s\" (encodeNode __trip)\n"
                      // Wire equality: the decoded tree equals itself and its re-decode — the
                      // comparison the tree-algebra families make, which did not compile before.
                      + "printfn \"eq\\t%b\" (decodeNode (encodeNode __trip) = Ok __trip)\n"

                  SecondVocabulary.withTemp ".fsx" fsx (fun path ->
                      match SecondVocabulary.run "dotnet" ("fsi \"" + path + "\"") with
                      | None -> skiptest "dotnet not on PATH"
                      | Some(code, _, stderr) when code <> 0 -> failtestf "fsi failed: %s" stderr
                      | Some(_, stdout, _) ->
                          let got = SecondVocabulary.lines stdout

                          let expected =
                              (SecondVocabulary.documents |> List.map (fun w -> "ok\t" + w))
                              @ SecondVocabulary.refusedLines ()
                              @ [ "trip\t" + expectedTrip; "eq\ttrue" ]

                          Expect.equal got expected "the F# host agrees on every document, the scaffold, and equality"))

          testCase
              "the TypeScript scaffold fills declared defaults, and the encoder writes the interpreter's bytes"
              (fun _ ->
                  let tripSrc =
                      match
                          Gen.typescriptValue (checkedOf SecondVocabulary.idl) TNode SecondVocabulary.authoredTrip
                      with
                      | Ok s -> s
                      | Error e -> failtestf "typescriptValue: %s" (CodegenError.describe e)

                  Expect.stringContains tripSrc "quantity: 1" "an omit-at-default member is present"
                  Expect.stringContains tripSrc "approximate: false" "a record's omit-at-default member is present"
                  Expect.stringContains tripSrc "status: { $type: \"Unpacked\" }" "an omit-at-default union is present"

                  let tsModule =
                      match Gen.typescriptModule (checkedOf SecondVocabulary.idl) SecondVocabulary.tags with
                      | Ok m -> m
                      | Error e -> failtestf "TS codegen: %s" (CodegenError.describe e)

                  let expectedTrip =
                      match Encode.encode SecondVocabulary.idl SecondVocabulary.authoredTrip with
                      | Ok w -> w
                      | Error m -> failtestf "interpreter: %s" m

                  SecondVocabulary.withTemp
                      ".mjs"
                      (tsModule + "\n\nconsole.log(encodeNode(" + tripSrc + "));\n")
                      (fun path ->
                          match SecondVocabulary.run "node" ("\"" + path + "\"") with
                          | None -> skiptest "node not on PATH"
                          | Some(code, _, stderr) when code <> 0 -> failtestf "node failed: %s" stderr
                          | Some(_, stdout, _) ->
                              Expect.equal (stdout.Trim()) expectedTrip "byte-identical to the interpreter"))

          testCase "the TypeScript declarations describe the decoder's shape" (fun _ ->
              match Gen.typescriptDeclarations (checkedOf SecondVocabulary.idl) SecondVocabulary.tags with
              | Error e -> failtestf "declarations: %s" (CodegenError.describe e)
              | Ok d ->
                  for expected in
                      [ "export type Category = \"clothing\" | \"documents\" | \"first-aid\";"
                        "export type Weight = { grams: number; approximate: boolean };"
                        "export type Status = { $type: \"Unpacked\" } | { $type: \"Packed\" } | { $type: \"Borrowed\"; lender: string };"
                        "departs: string"
                        "notes?: string"
                        "quantity: number"
                        "onPacked?: unknown"
                        "export type NodeKind = TripSpec | BagSpec | ItemSpec;"
                        "export declare function encodeNode(n: Node): string;" ] do
                      Expect.stringContains d expected expected)

          testCase
              "the scaffold refuses a hosted value outside its form, and an undeclared hosted slot, as typed values"
              (fun _ ->
                  let trip departs =
                      VNode("t", "Trip", [ "title", VStr "x"; "departs", departs; "nights", VInt 1; "bags", VList [] ])

                  match Gen.fsharpValue (checkedOf SecondVocabulary.idl) TNode (trip (VJson(JStr "2026-02-30"))) with
                  | Error(CodegenError.UnsupportedConstruct _) -> ()
                  | other -> failtestf "expected a typed refusal, got %A" other

                  let undeclared =
                      { SecondVocabulary.idl with
                          Kinds =
                              [ SecondVocabulary.kind
                                    "Trip"
                                    [ SecondVocabulary.field
                                          "departs"
                                          (THosted
                                              { SecondVocabulary.date with
                                                  Wire = None
                                                  Format = None })
                                          Required ] ] }

                  match
                      Gen.fsharpValue
                          (checkedOf undeclared)
                          TNode
                          (VNode("t", "Trip", [ "departs", VJson(JStr "2026-10-03") ]))
                  with
                  | Error(CodegenError.UnsupportedConstruct _) -> ()
                  | other -> failtestf "expected a typed refusal, got %A" other) ]
