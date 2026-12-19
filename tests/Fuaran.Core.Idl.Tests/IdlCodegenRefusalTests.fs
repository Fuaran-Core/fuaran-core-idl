module Fuaran.Core.Tests.IdlCodegenRefusalTests

open Expecto
open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types

// ---------------------------------------------------------------------------
// Revision 195 — the codegen's refusals are DATA.
//
// Guiding principle 3 says every rejection is a typed envelope naming the failure
// and the valid alternatives, never an exception. The IDL generator broke it in
// thirteen places: a required node-envelope member, an op-vocabulary slot in each
// of the five recursive emitters, a HostOnly field that declared no placeholder, a
// transparent union case of the wrong arity in three backends, an unbounded
// generic-instantiation walk, and one "unreachable" arm in the proposal spike.
// Each crashed the generator with a sentence; every other refusal in the same file
// was already a `CodegenError`.
//
// These are the cases that used to throw. Each one asserts the SHAPE of the
// refusal (which typed case, naming what), not merely that something went wrong —
// a test that only asserted `Error` would pass against a single catch-all case and
// so would not hold the generator to GP5's "the refusal names the construct, and
// thereby the set that IS supported".
//
// The regression direction is covered too, and it is the half a refusal test can
// silently lose: a generator that refuses EVERYTHING passes every case below. So
// the required-envelope pair is stated both ways — WITH a declared default it must
// EMIT, and the emitted constructor must carry the default it was given.
// ---------------------------------------------------------------------------

let private f (name: string) (t: IdlType) (opt: Optionality) : IdlField =
    { Name = name
      Type = t
      Opt = opt
      Aliases = []
      Keyed = false
      Presence = None
      Annotations = Annotations.Empty }

/// A minimal one-kind vocabulary. Each test below perturbs exactly one thing about
/// it, so a refusal is attributable to that perturbation and to nothing else.
let private baseIdl: Idl =
    { Kinds =
        [ { Tag = "Note"
            Category = "leaf"
            Annotations = Annotations.Empty
            Fields = [ f "label" TStr Required ] } ]
      Unions = []
      Enums = []
      Records = []
      Defaults = []
      NodeFields = []
      Ops = []
      Wire = WireShape.Default
      Harden = HardenPolicy.Undeclared
      Contracts = [] }

let private kinds = [ "Note" ]

let private emitFs (idl: Idl) =
    Gen.fsharpModule "Refusal.Probe" (checkedOf idl) kinds

/// The vocabulary is fine and the generator must say so — the control every
/// refusal case below is measured against.
let private expectEmits (what: string) (r: Result<string, CodegenError>) : string =
    match r with
    | Ok src -> src
    | Error e -> failtestf "%s was refused, and should not have been: %s" what (CodegenError.describe e)

let private expectRefusal (what: string) (r: Result<string, CodegenError>) : CodegenError =
    match r with
    | Error e -> e
    | Ok _ -> failtestf "%s emitted a module where a typed refusal was required" what

[<Tests>]
let tests =
    testList
        "Revision 195 — codegen refusals are data"
        [
          // ── the node envelope ────────────────────────────────────────────

          testCase "a Required envelope member with NO declared default is refused as data" (fun _ ->
              let idl =
                  { baseIdl with
                      NodeFields = [ f "state" TStr Required ] }

              match expectRefusal "a Required envelope member with no default" (emitFs idl) with
              | CodegenError.RequiredEnvelopeField(field, ty, alternative) ->
                  Expect.equal field "state" "the refusal names the member"
                  Expect.equal ty TStr "and its declared type"

                  Expect.isTrue
                      (alternative.Contains "Optional" && alternative.Contains "default")
                      "and the alternatives an author can take"
              | other -> failtestf "expected RequiredEnvelopeField, got %A" other)

          testCase "a Required envelope member WITH a declared default is emitted, not refused" (fun _ ->
              // The shape the full node envelope needs. The default is addressed by the
              // EMPTY `IdlDefault.Kind`: the envelope has no kind tag, and a kind's tag is
              // its wire discriminator, so the empty address can name nothing else.
              let idl =
                  { baseIdl with
                      NodeFields = [ f "state" TStr Required ]
                      Defaults =
                          [ { Kind = ""
                              Field = "state"
                              Value = VStr "idle" } ] }

              let src =
                  expectEmits "a Required envelope member with a declared default" (emitFs idl)

              Expect.stringContains
                  src
                  "; State = \"idle\""
                  "the smart constructor fills the envelope member with its declared default"

              Expect.stringContains src "State: string" "and the member is a plain (non-option) field, like Required")

          testCase "the envelope default is addressed by kind, so a KIND's default does not fill it" (fun _ ->
              // The discriminating case: a default declared against the KIND rather than the
              // envelope must NOT satisfy the envelope member, or the address means nothing.
              let idl =
                  { baseIdl with
                      NodeFields = [ f "state" TStr Required ]
                      Defaults =
                          [ { Kind = "Note"
                              Field = "state"
                              Value = VStr "idle" } ] }

              match expectRefusal "a kind-addressed default standing in for an envelope one" (emitFs idl) with
              | CodegenError.RequiredEnvelopeField(field, _, _) ->
                  Expect.equal field "state" "the refusal still stands"
              | other -> failtestf "expected RequiredEnvelopeField, got %A" other)

          // ── the op vocabulary, in every backend that meets it ────────────

          testCase "an op-vocabulary slot is refused as data by the F# module emitter" (fun _ ->
              let idl =
                  { baseIdl with
                      Kinds =
                          [ { Tag = "Note"
                              Category = "leaf"
                              Annotations = Annotations.Empty
                              Fields = [ f "label" TStr Required; f "op" TOp Required ] } ] }

              match expectRefusal "a TOp slot" (emitFs idl) with
              | CodegenError.UnsupportedConstruct(construct, principle, alternative) ->
                  Expect.stringContains construct "op-vocabulary slot" "the refusal names the construct"
                  Expect.stringContains principle "GP4" "and the guiding principle behind it"
                  Expect.isFalse (alternative = "") "and states an alternative"
              | other -> failtestf "expected UnsupportedConstruct, got %A" other)

          testCase "an op-vocabulary slot is refused as data by the TYPE emitter" (fun _ ->
              // `Gen.fsharpTypes` published a bare `string` before this phase, which is
              // exactly why its refusal was a throw. The channel carries it now.
              let idl =
                  { baseIdl with
                      Kinds =
                          [ { Tag = "Note"
                              Category = "leaf"
                              Annotations = Annotations.Empty
                              Fields = [ f "kindSlot" TKind Required ] } ] }

              match expectRefusal "a TKind slot in the type emitter" (Gen.fsharpTypes (checkedOf idl)) with
              | CodegenError.UnsupportedConstruct(construct, _, _) ->
                  Expect.stringContains construct "type emitter" "the refusal names the backend that met it"
              | other -> failtestf "expected UnsupportedConstruct, got %A" other)

          testCase "an op-vocabulary slot is refused as data by the TypeScript backend" (fun _ ->
              let idl =
                  { baseIdl with
                      Kinds =
                          [ { Tag = "Note"
                              Category = "leaf"
                              Annotations = Annotations.Empty
                              Fields = [ f "op" (TList TOp) Required ] } ] }

              match expectRefusal "a TOp slot under a list" (Gen.typescriptModule (checkedOf idl) kinds) with
              | CodegenError.UnsupportedConstruct(construct, _, _) ->
                  Expect.stringContains construct "TypeScript" "the refusal names the backend that met it"
              | other -> failtestf "expected UnsupportedConstruct, got %A" other)

          // ── the two IDL defects that used to crash the generator ─────────

          // Revision 877 — a vocabulary the declaration check refuses reaches no entry, so the refusal a
          // backend gave it is now the check's, at the member's path.
          testCase "a HostOnly field that is not a TFn is refused by the declaration check" (fun _ ->
              // A HostOnly slot is wire-absent by declaration, so its placeholder is the only
              // thing that can put a value back; one that declares none is under-determined.
              let idl =
                  { baseIdl with
                      Kinds =
                          [ { Tag = "Note"
                              Category = "leaf"
                              Annotations = Annotations.Empty
                              Fields = [ f "label" TStr Required; f "motion" TStr HostOnly ] } ] }

              Expect.equal
                  (checkFaults idl)
                  [ "$[\"kinds\"][0][\"fields\"][1][\"optionality\"]: kind 'Note', field 'motion': a HostOnly field must be a TFn (it carries the host type and the placeholder), not TStr" ]
                  "the check names the field, what is wrong with it and the declaration that would fix it")

          // Revision 747 (DECISIONS.md D307) — the TypeScript entries emitted a module, declarations and a
          // value for the field the F# entries refuse. Revision 877 — no entry is handed it: the declaration
          // check refuses it, in one sentence, wherever the member is declared: a kind's, the node
          // envelope's, a record's and a union case's.
          testCase "a HostOnly field that is not a TFn is refused by the check wherever it is declared" (fun _ ->
              let hostOnly = f "motion" TStr HostOnly

              let note fields =
                  [ { (List.head baseIdl.Kinds) with
                        Fields = fields } ]

              let positions =
                  [ "a kind's own member",
                    { baseIdl with
                        Kinds = note [ f "label" TStr Required; hostOnly ] }
                    "the node envelope's",
                    { baseIdl with
                        NodeFields = [ hostOnly ] }
                    "a record's",
                    { baseIdl with
                        Kinds = note [ f "label" TStr Required; f "r" (TRecord("R", [])) Required ]
                        Records =
                            [ { Name = "R"
                                Params = []
                                Fields = [ f "x" TInt Required; hostOnly ]
                                Annotations = Annotations.Empty
                                Inline = false } ] }
                    "a union case's",
                    { baseIdl with
                        Kinds = note [ f "label" TStr Required; f "u" (TUnion("U", [])) Required ]
                        Unions =
                            [ { Name = "U"
                                Params = []
                                Cases =
                                  [ { Tag = "A"
                                      Fields = [ f "x" TInt Required; hostOnly ]
                                      Annotations = Annotations.Empty
                                      Hosted = None } ]
                                Annotations = Annotations.Empty
                                TagRule = UnionTagRule.CaseName
                                Discrimination = UnionDiscrimination.Tagged } ] } ]

              for where, idl in positions do
                  match checkFaults idl with
                  | [ fault ] ->
                      Expect.stringContains
                          fault
                          "field 'motion': a HostOnly field must be a TFn (it carries the host type and the placeholder), not TStr"
                          (where + ": one fault, in one sentence")
                  | faults -> failtestf "%s: expected one fault, got %A" where faults)

          testCase "a declared transparent union case of the wrong arity is refused by the declaration check" (fun _ ->
              // A transparent case is on the wire BARE, so its single field IS the encoding;
              // a two-field case has no unambiguous bare form.
              let idl =
                  { baseIdl with
                      Kinds =
                          [ { Tag = "Note"
                              Category = "leaf"
                              Annotations = Annotations.Empty
                              Fields = [ f "src" (TUnion("Src", [])) Required ] } ]
                      Unions =
                          [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                              Name = "Src"
                              Params = []
                              Cases =
                                [ { Hosted = None
                                    Tag = "Pair"
                                    Fields = [ f "a" TStr Required; f "b" TStr Required ]
                                    Annotations = Annotations.Empty } ]
                              Annotations = Annotations.Empty
                              Discrimination = UnionDiscrimination.Tagged } ]
                      Harden =
                          { HardenPolicy.Undeclared with
                              TransparentUnions = [ "Src", "Pair" ] } }

              // Revision 877 — the backends that refused it by name are handed no vocabulary the check refuses.
              Expect.equal
                  (checkFaults idl)
                  [ "$[\"harden\"][\"transparentUnions\"][0]: harden policy: transparent case 'Src.Pair' must carry exactly one field — it is on the wire BARE" ]
                  "the check names the case and what a transparent case must carry")

          // ── the rendering, which is where a refusal becomes readable ─────

          testCase "each new case renders a one-line refusal naming its subject" (fun _ ->
              let envelope =
                  CodegenError.describe (CodegenError.RequiredEnvelopeField("state", TStr, "declare it Optional"))

              let construct =
                  CodegenError.describe (
                      CodegenError.UnsupportedConstruct("an op slot", "GP4", "declare it otherwise")
                  )

              Expect.stringContains envelope "state" "the envelope refusal names the member"
              Expect.stringContains envelope "declare it Optional" "and carries the alternative through"
              Expect.stringContains construct "an op slot" "the construct refusal names the construct"
              Expect.stringContains construct "GP4" "and the principle"

              for line in [ envelope; construct ] do
                  Expect.isFalse (line.Contains "\n") "a described refusal is ONE line"
                  Expect.isFalse (line = "") "and is never empty") ]

// ---------------------------------------------------------------------------
// Revision 293 — declared support is held to the vocabulary: a doc path the emission never
// consults, a case refine on no referenced case, a projection on no selected kind. Each
// used to be dropped without a word; each is a typed refusal now.
// ---------------------------------------------------------------------------

let private withSupport (sup: GenSupport) (idl: Idl) =
    Gen.fsharpModuleWith sup "Refusal.Probe" (checkedOf idl) kinds

let private unionIdl: Idl =
    { baseIdl with
        Kinds =
            [ { Tag = "Note"
                Category = "leaf"
                Annotations = Annotations.Empty
                Fields = [ f "label" TStr Required; f "source" (TUnion("Source", [])) Required ] } ]
        Unions =
            [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                Name = "Source"
                Params = []
                Cases =
                  [ { Hosted = None
                      Tag = "Inline"
                      Fields = [ f "text" TStr Required ]
                      Annotations = Annotations.Empty } ]
                Annotations = Annotations.Empty
                Discrimination = UnionDiscrimination.Tagged } ] }

let private unsupported (what: string) (r: Result<string, CodegenError>) : string =
    match expectRefusal what r with
    | CodegenError.UnsupportedConstruct(construct, _, _) -> construct
    | other -> failtestf "%s: refused through a different case: %s" what (CodegenError.describe other)

[<Tests>]
let supportTests =
    testList
        "Revision 293 — declared support is validated against the vocabulary"
        [ testCase "a doc path the emitter consults is rendered, and the control emits" (fun _ ->
              let sup =
                  { GenSupport.Empty with
                      Docs = Map.ofList [ "type:NoteSpec", [ "/// A note." ] ] }

              let src = expectEmits "a well-spelled doc path" (withSupport sup baseIdl)
              Expect.stringContains src "/// A note." "the doc reached the artefact")

          testCase "a doc path the emission never consults is a refusal naming the path, not a silent drop" (fun _ ->
              let sup =
                  { GenSupport.Empty with
                      Docs = Map.ofList [ "type:Nte", [ "/// A note." ] ] }

              Expect.equal
                  (unsupported "a mistyped doc path" (withSupport sup baseIdl))
                  "a declared support doc at path 'type:Nte'"
                  "the refusal names the path")

          testCase "a case refine on no referenced union case is a refusal" (fun _ ->
              let good =
                  { GenSupport.Empty with
                      CaseRefines = Map.ofList [ "Source.Inline", "Ok(Source.Inline(text))" ] }

              expectEmits "a refine on a declared case" (withSupport good unionIdl) |> ignore

              let bad =
                  { GenSupport.Empty with
                      CaseRefines = Map.ofList [ "Source.Inlne", "Ok(Source.Inline(text))" ] }

              Expect.equal
                  (unsupported "a mistyped refine key" (withSupport bad unionIdl))
                  "a declared case refine for 'Source.Inlne'"
                  "the refusal names the key")

          testCase "a kind projection on no selected kind is a refusal" (fun _ ->
              let projection: KindProjection =
                  { SpecDecl = "NoteSpec = { Label: string }"
                    Encoder = "and private encNoteSpec (s: NoteSpec) : JVal = JObj [ \"label\", JStr s.Label ]"
                    Decoder =
                      "and private decNoteSpec (j: JVal) : Result<NoteSpec, string> = jprop \"label\" j |> Result.bind jstr |> Result.map (fun l -> { Label = l })"
                    Mk = None
                    MapMsg = None
                    RecordFields = None }

              let bad =
                  { GenSupport.Empty with
                      KindProjections = Map.ofList [ "Notes", projection ] }

              Expect.equal
                  (unsupported "a projection on an unknown kind" (withSupport bad baseIdl))
                  "a declared kind projection for 'Notes'"
                  "the refusal names the kind") ]

// ---------------------------------------------------------------------------
// Revision 384 — the scaffold's generated code refuses, too.
//
// A hosted slot's value is built at the scaffold's RUN time by the slot's own codec, which can
// refuse it — the generator cannot run host source, so a value inside the declared wire form can
// still be one the codec does not admit. The scaffold used to emit `failwith __e` there, into
// the consumer's source. It now emits a `Result<'T, DecodeError>`: each hosted value decoded
// ahead of the construction, its refusal the generated decoders' own (D109). Planted here with a
// codec that refuses a negative stamp — inside the declared wire form (an int), outside the
// codec's admission — and run, because a refusal in emitted source is only evidence once the
// emitted source has been compiled and has refused.
// ---------------------------------------------------------------------------

/// A hosted stamp: an `int` on the host and the wire, whose codec admits only a non-negative one.
let private stamp: HostedCodec =
    { Refusal = Fuaran.Core.Idl.HostedRefusal.Sentence
      FSharp = "int"
      Encode = "(fun (n: int) -> JInt n)"
      Decode = "(fun (j: JVal) -> match j with JInt n when n >= 0 -> Ok n | _ -> Error \"a negative stamp\")"
      Wire = Some TInt
      Format = None }

let private stampedIdl: Idl =
    { baseIdl with
        Kinds =
            [ { Tag = "Note"
                Category = "leaf"
                Annotations = Annotations.Empty
                Fields = [ f "label" TStr Required; f "stamp" (THosted stamp) Required ] } ] }

let private stamped (n: int) : IdlValue =
    VNode("n", "Note", [ "label", VStr "x"; "stamp", VJson(JInt n) ])

[<Tests>]
let scaffoldRefusalTests =
    testList
        "Revision 384 — the scaffold emits a refusal, not a failwith"
        [ testCase "a hosted value is decoded ahead of the construction; the source holds no failwith" (fun _ ->
              let src =
                  expectEmits "a stamped note" (Gen.fsharpValue (checkedOf stampedIdl) TNode (stamped -3))

              Expect.isFalse (src.Contains "failwith") "no failwith in the emitted source"
              Expect.stringContains src "Fuaran.Core.DecodeCode.OutOfRange" "the generated decoders' refusal"
              Expect.stringContains src "Stamp = __h0" "the slot's place is the bound value"

              // Nothing hosted: still a Result, so the expression's type does not depend on the value.
              Expect.equal
                  (Gen.fsharpValue (checkedOf stampedIdl) TStr (VStr "x"))
                  (Ok "(Ok(\"x\") : Result<_, Fuaran.Core.DecodeError>)")
                  "Ok of the literal")

          testCase "compiled, the scaffold answers Error for the value its codec refuses and Ok otherwise" (fun _ ->
              let decls =
                  match Gen.fsharpModule "Stamped" (checkedOf stampedIdl) kinds with
                  | Ok m -> m.Replace("module Stamped\n", "")
                  | Error e -> failtestf "F# codegen: %s" (CodegenError.describe e)

              let scaffold (n: int) =
                  expectEmits "a stamped note" (Gen.fsharpValue (checkedOf stampedIdl) TNode (stamped n))

              let report (name: string) (n: int) =
                  "match "
                  + scaffold n
                  + " with\n"
                  + "| Ok v -> printfn \"ok\t%s\" (encodeNode v)\n"
                  + "| Error e -> printfn \"err\t%s\t%s\t%s\" (DecodeError.codeName e.Code) e.Expected e.Message\n"
                  |> fun body ->
                      "let "
                      + name
                      + " () =\n    "
                      + body.Replace("\n", "\n    ")
                      + "\n"
                      + name
                      + " ()\n"

              let dllRef (name: string) =
                  "#r @\""
                  + System.IO.Path.Combine(System.AppContext.BaseDirectory, name)
                  + "\"\n"

              let fsx =
                  dllRef "Fuaran.Core.Text.dll"
                  + dllRef "Fuaran.Core.Wire.dll"
                  + dllRef "Fuaran.Core.Tree.dll"
                  + dllRef "Fuaran.Core.Validator.dll"
                  + decls
                  + "\n\n"
                  + report "refused" -3
                  + report "admitted" 4

              let path =
                  System.IO.Path.Combine(
                      System.IO.Path.GetTempPath(),
                      sprintf "fuaran-384-%s.fsx" (System.Guid.NewGuid().ToString("N"))
                  )

              System.IO.File.WriteAllText(path, fsx)

              try
                  match ChildProcess.run (ChildProcess.command "dotnet" ("fsi \"" + path + "\"")) with
                  | Error _ -> skiptest "dotnet not on PATH — the compiled scaffold check is skipped"
                  | Ok p ->
                      let out = p.Stdout

                      if p.Exit <> 0 then
                          failtestf "fsi failed (%d): %s" p.Exit p.Stderr

                      let lines =
                          out.Replace("\r\n", "\n").Split('\n')
                          |> Array.filter (fun l -> l <> "")
                          |> List.ofArray

                      Expect.equal
                          lines
                          [ "err\tOutOfRange\ta value the slot's host codec admits\t"
                            + DecodeError.sentence
                                DecodeCode.OutOfRange
                                "a value the slot's host codec admits"
                                "a negative stamp"
                            "ok\t"
                            + (match Encode.encode stampedIdl (stamped 4) with
                               | Ok w -> w
                               | Error m -> failtestf "interpreter: %s" m) ]
                          "the codec's refusal is a DecodeError, and an admitted value constructs"
              finally
                  try
                      System.IO.File.Delete path
                  with _ ->
                      ()) ]

// ---------------------------------------------------------------------------
// Revision 749 (D309) — each backend refuses by name the names it would file twice: the schema's
// `$defs` (kinds, ops and the types that take no argument share it), and the F# module (its own
// types, and the types it names from its opened namespaces, beside the vocabulary's).
// ---------------------------------------------------------------------------

let private record749 (name: string) (pars: string list) : IdlRecord =
    { Name = name
      Params = pars
      Fields = [ f "n" TInt Required ]
      Annotations = Annotations.Empty
      Inline = false }

let private union749 (name: string) (pars: string list) : IdlUnion =
    { Name = name
      Params = pars
      Cases =
        [ { Tag = "Held"
            Fields =
              [ f
                    "v"
                    (match pars with
                     | p :: _ -> TVar p
                     | [] -> TInt)
                    Required ]
            Annotations = Annotations.Empty
            Hosted = None }
          { Tag = "Empty"
            Fields = []
            Annotations = Annotations.Empty
            Hosted = None } ]
      Annotations = Annotations.Empty
      TagRule = UnionTagRule.CaseName
      Discrimination = UnionDiscrimination.Tagged }

let private kind749 (tag: string) (fields: IdlField list) : IdlKind =
    { Tag = tag
      Category = "leaf"
      Annotations = Annotations.Empty
      Fields = fields }

/// The base vocabulary with a kind `Holder` holding `t`, so the declaration it names is reached.
let private holding (t: IdlType) (idl: Idl) : Idl =
    { idl with
        Kinds = idl.Kinds @ [ kind749 "Holder" [ f "x" t Optional ] ] }

/// Revision 749 — the types a generated F# module names from its opened namespaces (Core's and
/// FSharp.Core's), each with the number of type arguments it is written with: an identifier not
/// read through a `.` (a module or a case), not a record label, outside a comment, that one of those
/// namespaces exports at that arity.
let private namedTypes (text: string) : Set<string * int> =
    let source (t: System.Type) =
        let n = t.Name

        let n =
            match n.IndexOf '`' with
            | -1 -> n
            | i -> n.Substring(0, i)

        (if n.StartsWith "FSharp" then n.Substring 6 else n), t.GetGenericArguments().Length

    let exported (a: System.Reflection.Assembly) (namespaces: string list) =
        a.GetExportedTypes()
        |> Array.filter (fun t -> not t.IsNested && List.contains t.Namespace namespaces)
        |> Array.map source

    let universe =
        [ typeof<JVal>.Assembly
          typeof<DecodeError>.Assembly
          typeof<NodeWitness<int, int>>.Assembly
          typeof<Validator.RuleRegistry<int, int>>.Assembly ]
        |> List.collect (fun a -> exported a [ "Fuaran.Core" ] |> List.ofArray)
        |> List.append (
            exported typeof<int list>.Assembly [ "Microsoft.FSharp.Core"; "Microsoft.FSharp.Collections" ]
            |> List.ofArray
        )
        |> Set.ofList

    let code =
        text.Replace("\r\n", "\n").Split('\n')
        |> Array.map (fun l ->
            match l.IndexOf "//" with
            | -1 -> l
            | i -> l.Substring(0, i))
        |> String.concat "\n"

    let arityAt (i: int) =
        if i < code.Length && code[i] = '<' then
            let rec walk j depth n =
                match code[j] with
                | '<'
                | '('
                | '[' -> walk (j + 1) (depth + 1) n
                | '>'
                | ')'
                | ']' when depth = 1 -> n
                | '>'
                | ')'
                | ']' -> walk (j + 1) (depth - 1) n
                | ',' when depth = 1 -> walk (j + 1) depth (n + 1)
                | _ -> walk (j + 1) depth n

            walk i 0 1
        else
            0

    System.Text.RegularExpressions.Regex.Matches(code, @"(?<![\.\w'])(?<!\{ )(?<!; )[A-Z][A-Za-z0-9_]*\b(?![\.:])")
    |> Seq.map (fun m -> m.Value, arityAt (m.Index + m.Length))
    |> Seq.filter universe.Contains
    |> Set.ofSeq

/// Revision 749 — the `<Name>` of every encoder a generated module defines as `enc<Name>` for no type it
/// declares: the encoders its templates define, which a vocabulary type's encoder would shadow.
let private helperEncoders (text: string) : Set<string> =
    let rx (pattern: string) =
        System.Text.RegularExpressions.Regex.Matches(text, pattern)
        |> Seq.map (fun m -> m.Groups[1].Value)
        |> Set.ofSeq

    let declared =
        rx @"(?m)^\s*(?:type|and)(?: private)?(?: \[<[^>]*>\])* ([A-Z][A-Za-z0-9_]*)"

    let encoders =
        rx @"(?m)^\s*(?:let|and)(?: rec)?(?: inline)?(?: private)? enc([A-Z][A-Za-z0-9_]*)\b"

    Set.difference encoders declared

/// A vocabulary reaching every helper the module can take: the wider scalars, the containers, a
/// generic union with an omitted default, a record, a node list, arbitrary JSON.
let private broadIdl: Idl =
    { baseIdl with
        Kinds =
            baseIdl.Kinds
            @ [ kind749
                    "Broad"
                    [ f "i64" TInt64 Optional
                      f "dec" TDecimal Optional
                      f "byt" TBytes Optional
                      f "tod" TTimeOfDay Optional
                      f "dur" TDuration Optional
                      f "m" (TMap TInt) Optional
                      f "s" (TSet TInt) Optional
                      f "km" (TKeyedMap(TInt, TInt)) Optional
                      f "tu" (TTuple [ TInt; TStr ]) Optional
                      f "kids" (TList TNode) Optional
                      f "j" TJson Optional
                      f "g" (TUnion("Gen", [ TInt ])) (OmitDefault(VUnion("Empty", [])))
                      f "r" (TRecord("Rcd", [])) Optional
                      f "fl" TFloat Optional ] ]
        Unions = [ union749 "Gen" [ "T" ] ]
        Records = [ record749 "Rcd" [] ] }

/// The module for every kind the vocabulary declares.
let private emitAll (idl: Idl) =
    Gen.fsharpModule "Refusal.Probe" (checkedOf idl) (idl.Kinds |> List.map _.Tag)

let private schemaRefusal (what: string) (idl: Idl) : string =
    unsupported what (Gen.jsonSchema (checkedOf idl))

[<Tests>]
let filedTwiceTests =
    testList
        "Revision 749 — a name a backend would file twice is refused by name"
        [ testCase "the schema: a kind and a type, an op and a type, an op and a kind of one name" (fun _ ->
              let pt =
                  holding
                      (TRecord("Pt", []))
                      { baseIdl with
                          Records = [ record749 "Pt" [] ] }

              let ptKind =
                  { pt with
                      Kinds = pt.Kinds @ [ kind749 "Pt" [ f "x" TInt Required ] ] }

              Expect.stringContains
                  (schemaRefusal "kind and record" ptKind)
                  "the record 'Pt' and the kind 'Pt' under one JSON Schema definition 'Pt'"
                  "names both"

              let unionKind =
                  { holding
                        (TUnion("Pt", []))
                        { baseIdl with
                            Unions = [ union749 "Pt" [] ] } with
                      Kinds =
                          baseIdl.Kinds
                          @ [ kind749 "Holder" [ f "x" (TUnion("Pt", [])) Optional ]; kind749 "Pt" [] ] }

              Expect.stringContains
                  (schemaRefusal "kind and union" unionKind)
                  "the union 'Pt' and the kind 'Pt'"
                  "names both"

              let opRecord = { pt with Ops = [ kind749 "Pt" [] ] }

              Expect.stringContains
                  (schemaRefusal "op and record" opRecord)
                  "the record 'Pt' and the op 'Pt'"
                  "names both"

              let opKind =
                  { baseIdl with
                      Ops = [ kind749 "Note" [] ] }

              Expect.stringContains
                  (schemaRefusal "op and kind" opKind)
                  "the kind 'Note' and the op 'Note'"
                  "names both")

          testCase "the schema files a generic declaration only under its instances, so it is not refused" (fun _ ->
              let generic =
                  { holding
                        (TUnion("Pt", [ TInt ]))
                        { baseIdl with
                            Unions = [ union749 "Pt" [ "T" ] ] } with
                      Kinds =
                          baseIdl.Kinds
                          @ [ kind749 "Holder" [ f "x" (TUnion("Pt", [ TInt ])) Optional ]
                              kind749 "Pt" [] ] }

              expectEmits "a generic union beside a kind of its name" (Gen.jsonSchema (checkedOf generic))
              |> ignore)

          testCase "F#: a type named as the module's own Node, NodeKind or a kind's spec" (fun _ ->
              for name in [ "Node"; "NodeKind"; "NoteSpec" ] do
                  let idl =
                      holding
                          (TRecord(name, []))
                          { baseIdl with
                              Records = [ record749 name [] ] }

                  let refusal = CodegenError.describe (expectRefusal name (emitAll idl))
                  Expect.stringContains refusal (sprintf "a vocabulary type named '%s' in the F# module" name) "named"
                  Expect.stringContains refusal "rename the type" "with the TypeScript sentence"
                  Expect.isError (Gen.fsharpTypes (checkedOf idl)) "the types alone declare it twice too")

          testCase
              "F#: a type named as a type the module references, at its arity, is refused; at another it emits"
              (fun _ ->
                  for name, arity in Fuaran.Core.Idl.Emit.FSharpTypes.referencedTypes do
                      let pars = List.init arity (sprintf "P%d")
                      let at = TUnion(name, pars |> List.map (fun _ -> TInt))

                      let idl =
                          holding
                              at
                              { baseIdl with
                                  Unions = [ union749 name pars ] }

                      let refusal = CodegenError.describe (expectRefusal name (emitAll idl))

                      Expect.stringContains
                          refusal
                          (sprintf
                              "a vocabulary type named '%s' in the F# module beside the type '%s' the module references"
                              name
                              name)
                          "named"

                      expectEmits (name + ", the types alone") (Gen.fsharpTypes (checkedOf idl))
                      |> ignore

                  let result1 =
                      holding
                          (TUnion("Result", [ TInt ]))
                          { baseIdl with
                              Unions = [ union749 "Result" [ "T" ] ] }

                  expectEmits "Result<'T>" (emitAll result1) |> ignore)

          testCase "the referenced types are every type a generated module names from its opened namespaces" (fun _ ->
              let modules =
                  [ expectEmits
                        "the reference vocabulary"
                        (Gen.fsharpModuleWith
                            ReferenceIdl.support.Support
                            "Ref"
                            (checkedOf ReferenceIdl.refIdl)
                            (ReferenceIdl.refIdl.Kinds |> List.map _.Tag))
                    expectEmits
                        "the broad vocabulary"
                        (Gen.fsharpModule "Broad" (checkedOf broadIdl) [ "Note"; "Broad" ]) ]

              let named = modules |> List.map namedTypes |> Set.unionMany
              let reserved = Set.ofList Fuaran.Core.Idl.Emit.FSharpTypes.referencedTypes
              Expect.contains named ("JVal", 0) "the scan finds the types the module names"
              Expect.contains named ("Result", 2) "FSharp.Core's among them"
              Expect.equal (Set.difference named reserved) Set.empty "every type the module names is reserved"

              // The derived module names the keyed positions' witness besides.
              let derived = expectEmits "the derived vocabulary" (DeriveIdl.generate ())

              Expect.equal
                  (Set.difference
                      (namedTypes derived)
                      (Set.union reserved (Set.ofList Fuaran.Core.Idl.Emit.FSharpTypes.derivedReferencedTypes)))
                  Set.empty
                  "every type the derived module names is reserved"

              // And the functions: an encoder the templates define is named for a type the module would
              // name a vocabulary type's encoder after.
              let helpers = (derived :: modules) |> List.map helperEncoders |> Set.unionMany
              Expect.contains helpers "Set" "the scan finds the template's encoders"

              Expect.equal
                  (Set.difference
                      helpers
                      (Fuaran.Core.Idl.Emit.FSharpTypes.helperCodecNames |> List.map fst |> Set.ofList))
                  Set.empty
                  "every encoder the templates define is reserved")

          testCase
              "F#: a type named as an encoder the wider-data helpers define is refused where they are emitted"
              (fun _ ->
                  for name, onlyWider in Fuaran.Core.Idl.Emit.FSharpTypes.helperCodecNames do
                      for pars in [ []; [ "A"; "B" ] ] do
                          let at = TUnion(name, pars |> List.map (fun _ -> TInt))

                          let wider =
                              { baseIdl with
                                  Kinds =
                                      baseIdl.Kinds
                                      @ [ kind749 "Holder" [ f "x" at Optional; f "s" (TSet TInt) Optional ] ]
                                  Unions = [ union749 name pars ] }

                          let refusal = CodegenError.describe (expectRefusal name (emitAll wider))

                          Expect.stringContains
                              refusal
                              (sprintf
                                  "a vocabulary type named '%s' in the F# module beside the function 'enc%s' the module's %s define"
                                  name
                                  name
                                  (if onlyWider then "wider-data helpers" else "helpers"))
                              "named"

                  let plain =
                      holding
                          (TUnion("Set", []))
                          { baseIdl with
                              Unions = [ union749 "Set" [] ] }

                  expectEmits "a type named Set where no wider helper is emitted" (emitAll plain)
                  |> ignore)

          testCase "F#: the codec-only module refuses a type named as an encoder the helpers define" (fun _ ->
              for name, onlyWider in Fuaran.Core.Idl.Emit.FSharpTypes.helperCodecNames do
                  let idl =
                      { baseIdl with
                          Unions = [ union749 name [] ]
                          Records =
                              [ { record749 "Holder" [] with
                                    Fields = [ f "x" (TUnion(name, [])) Required; f "s" (TSet TInt) Optional ] } ] }

                  let request: CodecOnly =
                      { Roots = [ "Holder" ]
                        HostTypes = Map.ofList [ name, "Host." + name; "Holder", "Host.Holder" ] }

                  let refusal =
                      CodegenError.describe (
                          expectRefusal name (Gen.fsharpCodecModule GenSupport.Empty request "M" (checkedOf idl))
                      )

                  Expect.stringContains
                      refusal
                      (sprintf
                          "a vocabulary type named '%s' in the F# module beside the function 'enc%s' the module's %s define"
                          name
                          name
                          (if onlyWider then "wider-data helpers" else "helpers"))
                      "named")

          testCase "F#: a type named as the keyed positions' witness is refused by the derived module alone" (fun _ ->
              let idl =
                  { DeriveIdl.deriveIdl with
                      Kinds =
                          DeriveIdl.deriveIdl.Kinds
                          @ [ kind749 "Holder" [ f "x" (TUnion("KeyedWitness", [ TInt; TInt ])) Optional ] ]
                      Unions = DeriveIdl.deriveIdl.Unions @ [ union749 "KeyedWitness" [ "A"; "B" ] ] }

              let tags = idl.Kinds |> List.map _.Tag

              let refusal =
                  CodegenError.describe (
                      expectRefusal
                          "KeyedWitness"
                          (Gen.fsharpModuleDerived GenSupport.Empty DeriveIdl.derivations "M" (checkedOf idl) tags)
                  )

              Expect.stringContains
                  refusal
                  "a vocabulary type named 'KeyedWitness' in the F# module beside the type 'KeyedWitness' the derived module references"
                  "named"

              expectEmits "the module without the derivation" (Gen.fsharpModule "M" (checkedOf idl) tags)
              |> ignore) ]
