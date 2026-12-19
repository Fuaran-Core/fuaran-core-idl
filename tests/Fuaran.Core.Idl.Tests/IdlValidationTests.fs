module Fuaran.Core.Tests.IdlValidationTests

// ---------------------------------------------------------------------------
// Revision 292 — a vocabulary is validated data, and the generator escapes everything it
// splices.
//
// Four claims, each pinned here with a case that goes red when the mechanism behind it is
// removed: `Declare.errors` names every rule a vocabulary breaks and every loading path
// refuses what it names; every splice of IDL-authored text into generated source goes
// through `SourceLit` (a hostile enum wire string, a hostile annotation, a hostile category
// and a hostile discriminator never appear in an artefact as source); `Decode`, `Encode`
// and `Sample` are total over an adversarial vocabulary corpus; and the sampler draws only
// values the encoder accepts.
// ---------------------------------------------------------------------------

open System.IO
open System.Text.RegularExpressions
open Expecto
open Fuaran.Core
open Fuaran.Core.Idl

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
      Category = "test"
      Fields = fields
      Annotations = Annotations.Empty }

let private case (tag: string) (fields: IdlField list) : IdlUnionCase =
    { Hosted = None
      Tag = tag
      Fields = fields
      Annotations = Annotations.Empty }

/// A small well-formed vocabulary touching every rule's subject: a two-parameter union, an
/// enum with a wire mapping, a float slot with an INT default, a marker kind and a record.
let private small: Idl =
    { Kinds =
        [ kind
              "Note"
              [ f "text" TStr Required
                f "level" (TEnum "Level") (OmitDefault(VEnum "low"))
                f "ratio" TFloat (OmitDefault(VInt 2))
                f "tag" TStr Optional ]
          kind "Paired" [ f "p" (TUnion("Pair", [ TStr; TInt ])) Required ]
          kind "Marker" []
          kind "Shaped" [ f "shape" (TRecord("Shape", [])) Required; f "extra" TJson Optional ] ]
      Unions =
        [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
            Name = "Pair"
            Params = [ "A"; "B" ]
            Cases = [ case "Of" [ f "a" (TVar "A") Required; f "b" (TVar "B") Required ] ]
            Annotations = Annotations.Empty
            Discrimination = UnionDiscrimination.Tagged } ]
      Enums = [ Declare.enumWith "Level" [ "Low", "low"; "High", "high" ] ]
      Records =
        [ { Name = "Shape"
            Params = []
            Fields = [ f "w" TInt Required; f "label" TStr Optional ]
            Annotations = Annotations.Empty
            Inline = false } ]
      Defaults = []
      NodeFields = []
      Ops = []
      Wire = WireShape.Default
      Harden = HardenPolicy.Undeclared
      Contracts = [] }

/// An unpaired surrogate. Built from its code unit because an F# string literal cannot carry
/// one: the compiler reads `"\uD800"` as U+FFFD (measured), which is why `SourceLit.fsString`
/// writes U+FFFD for one too.
let private lone (unit: int) : string = string (char unit)

let private withKinds (ks: IdlKind list) (idl: Idl) = { idl with Kinds = idl.Kinds @ ks }

let private deprecated (message: string) : Annotations =
    { Annotations.Empty with
        Deprecated =
            Some
                { Replacement = None
                  Message = Some message } }

/// The adversarial vocabulary corpus: each entry breaks ONE rule, and names the fragment
/// its error must carry. Every one of them used to load through `Artifact.ofJson`.
let private adversarial: (string * string * Idl) list =
    [ "a quote in the discriminator",
      "discriminator",
      { small with
          Wire =
              { WireShape.Default with
                  Discriminator = "ty\"pe" } }
      "a dangling enum name", "enum 'Nope'", small |> withKinds [ kind "Bad" [ f "x" (TEnum "Nope") Required ] ]
      "a dangling record name",
      "record 'Nope'",
      small |> withKinds [ kind "Bad" [ f "x" (TRecord("Nope", [])) Required ] ]
      "a dangling union name", "union 'Nope'", small |> withKinds [ kind "Bad" [ f "x" (TUnion("Nope", [])) Required ] ]
      "a union applied to the wrong arity",
      "applies union 'Pair' to 1",
      small |> withKinds [ kind "Bad" [ f "x" (TUnion("Pair", [ TStr ])) Required ] ]
      // Revision 732 — a record's type parameters, each fault in the sentence a union's gets.
      "a record applied to the wrong arity",
      "applies record 'Shape' to 1",
      small
      |> withKinds [ kind "Bad" [ f "x" (TRecord("Shape", [ TStr ])) Required ] ]
      "a record field naming no parameter of its record",
      "type variable 'T' is not a parameter of the record declaring it",
      { small with
          Records =
              small.Records
              @ [ { Name = "Loose"
                    Params = []
                    Fields = [ f "v" (TVar "T") Required ]
                    Annotations = Annotations.Empty
                    Inline = false } ] }
      "a record's type parameter declared twice",
      "record 'Twice': type parameter 'T' is declared more than once",
      { small with
          Records =
              small.Records
              @ [ { Name = "Twice"
                    Params = [ "T"; "T" ]
                    Fields = [ f "v" (TVar "T") Required ]
                    Annotations = Annotations.Empty
                    Inline = false } ] }
      "a duplicate kind tag", "kind 'Note' is declared more than once", small |> withKinds [ kind "Note" [] ]
      "a duplicate case tag",
      "case 'Of' is declared more than once",
      { small with
          Unions =
              [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                  Name = "Pair"
                  Params = [ "A"; "B" ]
                  Cases = [ case "Of" []; case "Of" [] ]
                  Annotations = Annotations.Empty
                  Discrimination = UnionDiscrimination.Tagged } ] }
      "a type name declared twice",
      "type name 'Level'",
      { small with
          Records =
              small.Records
              @ [ { Name = "Level"
                    Params = []
                    Fields = []
                    Annotations = Annotations.Empty
                    Inline = false } ] }
      "a wrong-typed omit-at-default",
      "omit-at-default value does not fit",
      small |> withKinds [ kind "Bad" [ f "n" TInt (OmitDefault(VStr "zero")) ] ]
      "a wrong-typed declared default",
      "the value does not fit",
      { small with
          Defaults =
              [ { Kind = "Note"
                  Field = "text"
                  Value = VInt 3 } ] }
      "a HostOnly field that is not a TFn",
      "HostOnly field must be a TFn",
      small |> withKinds [ kind "Bad" [ f "h" TStr HostOnly ] ]
      "a field name that is not an identifier",
      "field 'a b' is not an identifier",
      small |> withKinds [ kind "Bad" [ f "a b" TStr Required ] ]
      "a kind tag that is source text",
      "kind 'X\"); evil(); (\"' is not an identifier",
      small |> withKinds [ kind "X\"); evil(); (\"" [] ]
      "a newline in a deprecation message",
      "line break or control character",
      small
      |> withKinds
          [ { kind "Bad" [] with
                Annotations = deprecated "retired\n__INJECTED__();" } ]
      "a newline in a category",
      "the category carries a line break",
      small
      |> withKinds
          [ { kind "Bad" [] with
                Category = "layout\n__INJECTED__();" } ]
      "an unbound type variable",
      "type variable 'Z'",
      { small with
          Unions =
              small.Unions
              @ [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                    Name = "Loose"
                    Params = [ "A" ]
                    Cases = [ case "One" [ f "v" (TVar "Z") Required ] ]
                    Annotations = Annotations.Empty
                    Discrimination = UnionDiscrimination.Tagged } ] }
      "an object-capable transparent case",
      "can encode to an object",
      { small with
          Unions =
              small.Unions
              @ [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                    Name = "Lit"
                    Params = []
                    Cases = [ case "Raw" [ f "v" TJson Required ] ]
                    Annotations = Annotations.Empty
                    Discrimination = UnionDiscrimination.Tagged } ]
          Harden =
              { HardenPolicy.Undeclared with
                  TransparentUnions = [ "Lit", "Raw" ] } }
      "an instantiation making a transparent case object-capable",
      "instantiates union 'Wrap'",
      { small with
          Unions =
              small.Unions
              @ [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                    Name = "Wrap"
                    Params = [ "T" ]
                    Cases = [ case "Bare" [ f "v" (TVar "T") Required ] ]
                    Annotations = Annotations.Empty
                    Discrimination = UnionDiscrimination.Tagged } ]
          Harden =
              { HardenPolicy.Undeclared with
                  TransparentUnions = [ "Wrap", "Bare" ] } }
      |> withKinds [ kind "Bad" [ f "w" (TUnion("Wrap", [ TRecord("Shape", []) ])) Required ] ]
      "an envelope field named kind under the nested shape",
      "field 'kind' is reserved",
      { small with
          NodeFields = [ f "kind" TStr Optional ] }
      // Revision 348 — a field named for a member every JavaScript object carries: `__proto__` sets
      // the prototype in a generated host's object literal, and an absent optional member of the
      // others reads the inherited function. Refused in every position a field is declared.
      "a kind field named __proto__",
      "field '__proto__' is reserved",
      small |> withKinds [ kind "Bad" [ f "__proto__" TStr Optional ] ]
      "a record field named constructor",
      "field 'constructor' is reserved",
      { small with
          Records =
              small.Records
              @ [ { Name = "Ctor"
                    Params = []
                    Fields = [ f "constructor" TStr Optional ]
                    Annotations = Annotations.Empty
                    Inline = false } ] }
      "a union case field named toString",
      "field 'toString' is reserved",
      { small with
          Unions =
              small.Unions
              @ [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                    Name = "Shown"
                    Params = []
                    Cases = [ case "One" [ f "toString" TStr Required ] ]
                    Annotations = Annotations.Empty
                    Discrimination = UnionDiscrimination.Tagged } ] }
      "an envelope field named valueOf",
      "field 'valueOf' is reserved",
      { small with
          NodeFields = [ f "valueOf" TStr Optional ] }
      "an op field named hasOwnProperty",
      "field 'hasOwnProperty' is reserved",
      { small with
          Ops = [ kind "Touch" [ f "hasOwnProperty" TStr Required ] ] }
      "an ill-formed wire string",
      "ill-formed UTF-16",
      { small with
          Enums = [ Declare.enumWith "Level" [ "Low", "low"; "High", "hi" + lone 0xD800 + "gh" ] ] } ]

let private noThrow (what: string) (thunk: unit -> 'a) : 'a option =
    try
        Some(thunk ())
    with e ->
        failtestf "%s raised %s: %s" what (e.GetType().Name) e.Message

[<Tests>]
let declareErrorsTests =
    testList
        "Revision 292 — Declare.errors"
        [ test "every vocabulary the suite certifies against is well-formed" {
              // The falsifier for the rules below: each one fires on the corpus, so an empty
              // list here is the rules NOT over-reaching onto real vocabularies.
              for name, idl in
                  [ "small", small
                    "mini", MiniIdl.miniIdl
                    "reference", ReferenceIdl.refIdl
                    "value-coverage", ReferenceIdl.valueCoverageIdl
                    "unsorted-coverage", ReferenceIdl.unsortedCoverageIdl
                    "second-domain", SecondDomainIdl.docIdl
                    "score", ScoreDomainIdl.scoreIdl
                    "doc-annotated", IdlDocAnnotationTests.docIdl ] do
                  Expect.isEmpty (Declare.errors idl) (sprintf "%s: Declare.errors" name)
          }

          test "Declare.enumAnnotate refuses an unknown or doubly-annotated case as an error list (Revision 384)" {
              // It raised (`failwithf`) — the one `Declare.*` function that did. Its refusal is now
              // `enumWireErrors`' sentence for the same defect, so the construction site and the
              // backstop name a dangling annotation identically.
              let level = Declare.enumWith "Level" [ "Low", "low"; "High", "high" ]

              let note =
                  { Annotations.Empty with
                      Since = Some "0.36.0" }

              match Declare.enumAnnotate [ "Low", note; "Medium", note; "Loud", note ] level with
              | Ok e -> failtestf "annotated cases the enum does not declare: %A" e
              | Error errs ->
                  Expect.equal
                      errs
                      [ "enum 'Level': annotation names case 'Medium', which the enum does not declare"
                        "enum 'Level': annotation names case 'Loud', which the enum does not declare" ]
                      "one error per unknown case, in authored order"

                  let byLiteral =
                      { small with
                          Enums =
                              [ { level with
                                    CaseAnnotations = [ "Medium", note ]
                                    Aliases = [] } ] }

                  Expect.contains
                      (Declare.enumWireErrors byLiteral |> List.map _.Detail)
                      errs.Head
                      "the backstop's own sentence"

              match Declare.enumAnnotate [ "Low", note; "Low", note ] level with
              | Error errs -> Expect.equal errs [ "enum 'Level': two annotation entries name the same case" ] "twice"
              | Ok e -> failtestf "annotated one case twice: %A" e

              match Declare.enumAnnotate [ "High", note ] level with
              | Ok e -> Expect.equal (e.AnnotationsOf "High") note "a declared case is annotated"
              | Error errs -> failtestf "refused a declared case: %A" errs
          }

          test "a default the encoder would refuse to write is refused at Declare, at its path (Revision 520)" {
              // A map value is an entry list, so it can carry one key twice: it is a value of the
              // slot's TYPE, so a check through `Encode.valueJson` admitted it, and the first
              // `encode` of a node carrying it refused (Revision 495's repeated-member guard). Through
              // the guarded renderer the declaration is refused where it is written.
              let twice = VMap [ "a", VInt 1; "a", VInt 2 ]

              let idl =
                  small |> withKinds [ kind "Bad" [ f "m" (TMap TInt) (OmitDefault twice) ] ]

              let i = idl.Kinds |> List.findIndex (fun k -> k.Tag = "Bad")

              match Declare.errors idl with
              | [ e ] ->
                  Expect.equal
                      e.At
                      [ PathSegment.Key "kinds"
                        PathSegment.Index i
                        PathSegment.Key "fields"
                        PathSegment.Index 0
                        PathSegment.Key "optionality"
                        PathSegment.Key "default" ]
                      "at the field's default"

                  Expect.stringContains e.Detail "repeated member" "naming the guard's class"

                  Expect.equal
                      (VocabularyFault.describe e)
                      (DecodePath.render e.At + ": " + e.Detail)
                      "its one line is the path and the detail"
              | errs -> failtestf "one fault, at the default: %A" errs

              // the declared-default twin, at its entry
              let declared =
                  { (small |> withKinds [ kind "Bad" [ f "m" (TMap TInt) Optional ] ]) with
                      Defaults =
                          [ { Kind = "Bad"
                              Field = "m"
                              Value = twice } ] }

              match Declare.errors declared with
              | [ e ] ->
                  Expect.equal
                      e.At
                      [ PathSegment.Key "defaults"; PathSegment.Index 0; PathSegment.Key "value" ]
                      "at the default entry's value"
              | errs -> failtestf "one fault, at the default entry: %A" errs
          }

          test "each adversarial vocabulary is refused, naming the rule it breaks" {
              for name, fragment, idl in adversarial do
                  let errs = Declare.errors idl
                  Expect.isNonEmpty errs (sprintf "%s: refused" name)

                  Expect.isTrue
                      (errs |> List.exists (fun e -> e.Detail.Contains fragment))
                      (sprintf "%s: an error names '%s' — got %A" name fragment errs)
          }

          // Revision 878 (DECISIONS.md D303.2) — a condition over a sibling the F* model holds as no member of the
          // holder's own. The model's refusal of it goes; the check's refusal of each shape it guarded is pinned
          // here. A field holding an inline record is Required, so a presence test over one is refused twice.
          test "a presence condition over a host-only sibling or one holding an inline declaration is refused" {
              let host =
                  { FSharp = "obj -> unit"
                    TypeScript = "() => void"
                    Placeholder = "ignore" }

              let over (sibling: IdlField) =
                  kind
                      "Bad"
                      [ sibling
                        { f "m" TStr Optional with
                            Presence = Some(WhenPresent sibling.Name) } ]

              let inlined =
                  { Name = "Box"
                    Params = []
                    Fields = [ f "w" TStr Required ]
                    Annotations = Annotations.Empty
                    Inline = true }

              let keyed =
                  { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                    Name = "Pick"
                    Params = []
                    Cases = [ case "A" [ f "ka" TStr Required ]; case "B" [ f "kb" TStr Required ] ]
                    Annotations = Annotations.Empty
                    Discrimination =
                      UnionDiscrimination.ByPresence
                          [ { Case = "A"
                              Key = "ka"
                              Synthesised = [] }
                            { Case = "B"
                              Key = "kb"
                              Synthesised = [] } ] }

              for what, idl, expected in
                  [ "host-only",
                    small |> withKinds [ over (f "cb" (TFn host) HostOnly) ],
                    [ "kind 'Bad', field 'm': the presence condition names 'cb', which is never on the wire" ]
                    "inline record",
                    { small with
                        Records = small.Records @ [ inlined ] }
                    |> withKinds [ over (f "box" (TRecord("Box", [])) Required) ],
                    [ "kind 'Bad', field 'm': the presence condition names 'box', which holds no member of its own"
                      "kind 'Bad', field 'm': a presence test needs an Optional sibling, and 'box' is never absent" ]
                    "keyed union",
                    { small with
                        Unions = small.Unions @ [ keyed ] }
                    |> withKinds [ over (f "pick" (TUnion("Pick", [])) Optional) ],
                    [ "kind 'Bad', field 'm': the presence condition names 'pick', which holds no member of its own" ] ] do
                  Expect.equal (Declare.errors idl |> List.map _.Detail) expected what
          }

          test "Revision 348 — a field named prototype is admitted: a plain object inherits no such member" {
              // The other half of the inherited-name rule (DECISIONS.md D114): `prototype` measured
              // clean through the generated TypeScript host on every path, so it is not refused.
              Expect.isEmpty
                  (Declare.errors (small |> withKinds [ kind "Proto" [ f "prototype" TStr Optional ] ]))
                  "prototype"

              Expect.isEmpty
                  (Declare.errors (small |> withKinds [ kind "Under" [ f "_proto_" TStr Optional ] ]))
                  "a name that only resembles one"
          }

          test "a zero-field kind and a zero-field record are well-formed, and the artifact carries them" {
              let idl =
                  { small with
                      Records =
                          small.Records
                          @ [ { Name = "Empty"
                                Params = []
                                Fields = []
                                Annotations = Annotations.Empty
                                Inline = false } ] }

              Expect.isEmpty (Declare.errors idl) "marker kind and empty record"

              match Artifact.parse (Artifact.render idl) with
              | Ok back -> Expect.equal (Artifact.render back.Idl) (Artifact.render idl) "the artifact round-trips"
              | Error e -> failtestf "the artifact did not read back: %s" e
          }

          test "Artifact.ofJson refuses a hand-edited idl.json, naming EVERY error" {
              // A quote in the discriminator, a newline in an annotation, a dangling type
              // name and a wrong-typed default, in one artifact — the acceptance's four.
              let bad =
                  { small with
                      Wire =
                          { WireShape.Default with
                              Discriminator = "ty\"pe" }
                      Defaults =
                          [ { Kind = "Note"
                              Field = "text"
                              Value = VInt 3 } ] }
                  |> withKinds
                      [ { kind "Bad" [ f "x" (TEnum "Nope") Required ] with
                            Annotations = deprecated "retired\n__INJECTED__();" } ]

              match Artifact.parse (Artifact.render bad) with
              | Ok _ -> failtest "a vocabulary with four errors loaded"
              | Error e ->
                  for fragment in [ "discriminator"; "line break"; "enum 'Nope'"; "does not fit" ] do
                      Expect.stringContains e fragment (sprintf "the refusal names '%s'" fragment)
          }

          test "Proposal.applyDelta refuses a delta whose vocabulary is not well-formed" {
              match Proposal.applyDelta (checkedOf small) [ AddKind(kind "Bad" [ f "x" (TEnum "Nope") Required ]) ] with
              | Ok _ -> failtest "a delta adding a dangling enum name applied"
              | Error e -> Expect.stringContains e "enum 'Nope'" "the refusal names the dangling enum"

              match Proposal.applyDelta (checkedOf small) [ AddKind(kind "Fine" [ f "x" TStr Required ]) ] with
              | Ok _ -> ()
              | Error e -> failtestf "a well-formed delta was refused: %s" e
          } ]

/// A payload a correct escaper can never emit verbatim: a quote, a line break, and a line
/// that would be live code if the break reached the output raw.
let private payload = "q\"\n__INJECTED__();"

/// Whether the first `__INJECTED__` on `line` stands inside a string literal, reading the line
/// from its start, where no literal is open: a `"` or `'` opens a literal, a backslash escapes the
/// character after it, and the delimiter that opened the literal closes it. A payload quote the
/// escaper left bare closes its literal, so the text after it reads as source.
let private insideLiteral (line: string) : bool =
    let at = line.IndexOf "__INJECTED__"
    let mutable quote: char option = None
    let mutable i = 0

    while i < at do
        match quote, line[i] with
        | Some _, '\\' -> i <- i + 1
        | Some q, c when c = q -> quote <- None
        | None, ('"' | '\'' as c) -> quote <- Some c
        | _ -> ()

        i <- i + 1

    quote.IsSome

/// No artefact line may carry the payload's second line as source — only inside a comment
/// line, or escaped inside a literal on a line that also carries the escaped break. The literal
/// must be open where `__INJECTED__` stands, so the payload's quote closed nothing.
let private expectNoInjection (what: string) (emitted: string) =
    Expect.isFalse (emitted.Contains payload) (what + ": the payload never appears verbatim")

    for line in emitted.Split('\n') do
        let t = line.TrimStart()

        if t.Contains "__INJECTED__" then
            Expect.isTrue
                (t.StartsWith "//"
                 || t.StartsWith "(*"
                 || (line.Contains "\\n__INJECTED__" && insideLiteral line))
                (sprintf "%s: the payload reached source as code: %s" what line)

/// A vocabulary built IN CODE carrying the payload in its category and annotation prose, which the
/// declaration check refuses (Revision 877: no entry is handed it).
let private hostile: Idl =
    { small with
        Kinds =
            [ { kind "Note" [ f "level" (TEnum "Level") (OmitDefault(VEnum payload)) ] with
                  Category = "layout" + payload
                  Annotations =
                      { Annotations.Empty with
                          Deprecated =
                              Some
                                  { Replacement = Some("r" + payload)
                                    Message = Some payload }
                          Since = Some("1" + payload) } } ]
        Enums = [ Declare.enumWith "Level" [ "Low", payload; "High", "high" ] ] }

/// Revision 723 — a hostile vocabulary the declaration check ADMITS, so the F* target models it: the
/// payload is an enum case's wire string, a string member's omit-at-default value and the literal a
/// `WhenEquals` condition compares that member with ([[hostile]]'s category and annotations are
/// refused by the check, and no entry is handed a vocabulary it refuses).
let private admittedHostile: Idl =
    { small with
        Kinds =
            [ kind
                  "Note"
                  [ f "level" (TEnum "Level") (OmitDefault(VEnum payload))
                    f "text" TStr (OmitDefault(VStr("t" + payload)))
                    { f "mode" TStr Optional with
                        Presence = Some(WhenEquals("text", VStr("t" + payload))) } ] ]
        Enums =
            [ { Declare.enumWith "Level" [ "Low", payload; "High", "high" ] with
                  Aliases = [ "High", [ "hi" ] ] } ] }

/// The F* model and proof script of [[admittedHostile]], under the names the prover is given.
let private admittedHostileFStar () : (string * Result<string, CodegenError>) list =
    [ "Phase723Hostile", FStarTarget.vocabularyModule "Phase723Hostile" (checkedOf admittedHostile) [ "Note" ]
      "Phase723HostileProofs",
      FStarTarget.proofsModule "Phase723HostileProofs" "Phase723Hostile" (checkedOf admittedHostile) [ "Note" ] ]

[<Tests>]
let sourceLitTests =
    testList
        "Revision 292 — SourceLit"
        [ test "a string literal's value is the authored string, for F#, TypeScript and F*" {
              let samples =
                  [ ""
                    "plain"
                    "q\"b\\s"
                    "a\nb\rc\td"
                    "nul\u0000bel\u0007"
                    "ls\u2028ps\u2029nel\u0085"
                    "astral-\U0001F600" ]

              for s in samples do
                  for name, lit in
                      [ "fsString", SourceLit.fsString s
                        "fsAttribute", SourceLit.fsAttribute s
                        "tsString", SourceLit.tsString s
                        "fstarString", SourceLit.fstarString s ] do
                      Expect.isFalse (lit.Contains "\n" || lit.Contains "\r") (sprintf "%s %A: no raw break" name s)

                      // The four escapes the policies write are JSON's own, so a JSON reader
                      // recovers the value exactly.
                      Expect.equal
                          (System.Text.Json.JsonSerializer.Deserialize<string>(lit))
                          s
                          (sprintf "%s %A: the literal's value" name s)
          }

          test "an unpaired surrogate is escaped in F# and TypeScript and replaced in F*" {
              Expect.equal (SourceLit.tsString ("a" + lone 0xDC00 + "b")) "\"a\\udc00b\"" "TypeScript spells it"
              Expect.equal (SourceLit.fsString ("a" + lone 0xD800 + "b")) "\"a\\ufffdb\"" "F#: no spelling, U+FFFD"
              Expect.equal (SourceLit.fstarString ("a" + lone 0xD800 + "b")) "\"a\\ufffdb\"" "F*: no spelling, U+FFFD"
              Expect.isFalse (SourceLit.isWellFormed ("x" + lone 0xDBFF)) "a trailing high surrogate"
              Expect.isTrue (SourceLit.isWellFormed "astral-\U0001F600") "a pair"
          }

          test "comment text is one line per authored line under every break, with nothing a comment cannot carry" {
              Expect.equal
                  (SourceLit.tsCommentLines "a\nb\r\nc\rd\u2028e\u2029f\u0085g")
                  [ "a"; "b"; "c"; "d"; "e"; "f"; "g" ]
                  "every break splits"

              Expect.equal
                  (SourceLit.fsDocLines ("x\u0001y" + lone 0xD800))
                  [ "x\uFFFDy\uFFFD" ]
                  "C0 and a lone surrogate"

              Expect.equal (SourceLit.fsDocLines "  \n ") [] "whitespace says nothing"
          }

          test "a TypeScript key is bare when JavaScript can spell it and a literal otherwise" {
              Expect.equal (SourceLit.tsKey "kind") "kind" "identifier"
              Expect.equal (SourceLit.tsKey "x: 1, y") "\"x: 1, y\"" "not an identifier"
              Expect.equal (SourceLit.tsStringSingle "it's \"q\"\n") "'it\\'s \"q\"\\n'" "the single-quoted spelling"
              Expect.equal (SourceLit.tsStringSingle "$type") "'$type'" "a plain key keeps its bytes"
          }

          test "go-red: hostile vocabulary text never reaches a generated artefact as source" {
              // Without SourceLit each of these emitted the payload's second line as code: the enum
              // wire string in an F# pattern and encoder literal, a string default and the literal a
              // condition compares with. Revision 877 — the category and annotation prose [[hostile]]
              // carries are the declaration check's to refuse, and no entry is handed what it refuses.
              Expect.isError (Declare.check hostile) "the check refuses the hostile category and annotations"
              let vocabulary = checkedOf admittedHostile
              let tags = [ "Note" ]

              for name, result in
                  [ "F# module", Gen.fsharpModule "Phase292.Hostile" vocabulary tags
                    "F# types", Gen.fsharpTypes vocabulary
                    "TypeScript module", Gen.typescriptModule vocabulary tags
                    "TypeScript declarations", Gen.typescriptDeclarations vocabulary tags ] do
                  match result with
                  | Ok emitted -> expectNoInjection name emitted
                  | Error e -> failtestf "%s refused the hostile vocabulary: %A" name e
          }

          test "go-red: hostile text a vocabulary the check admits carries reaches the F* model and proofs escaped" {
              // Without `SourceLit.fstarString` each site below emitted the payload's second line as
              // F* source: the enum case's wire string in the encoder, the condition's literal in the
              // constructor's refinement, and the default in the decoder and the proof script.
              Expect.isEmpty (Declare.errors admittedHostile) "the declaration check admits the vocabulary"
              // The escaped forms are spelt out by hand, never computed by the escaper under test:
              // the F* text of `q"`, an escaped break, then the payload's second line.
              let lit = "\"q\\\"\\n__INJECTED__();\""
              let tLit = "\"tq\\\"\\n__INJECTED__();\""

              let sites =
                  dict
                      [ "Phase723Hostile",
                        [ "the enum case's wire string", "JStr " + lit
                          "the condition's literal", "text = " + tLit
                          "the default the decoder answers", "Ok " + tLit ]
                        "Phase723HostileProofs", [ "the default the encoder omits", "(" + tLit + ")" ] ]

              for name, result in admittedHostileFStar () do
                  match result with
                  | Ok emitted ->
                      expectNoInjection name emitted

                      for what, escaped in sites[name] do
                          Expect.stringContains emitted escaped (sprintf "%s: %s is escaped" name what)
                  | Error e -> failtestf "%s refused a vocabulary the check admits: %A" name e
          }

          // The prover runs in the proof leg, not this suite; when `FSTAR_HOME` names the pinned
          // release, the same two modules are checked here at the leg's flags, so the escaped text is
          // shown to be F* the prover accepts, not only text no line runs.
          test "the hostile F* model and proofs verify where FSTAR_HOME names the prover" {
              match System.Environment.GetEnvironmentVariable "FSTAR_HOME" with
              | null
              | "" -> skiptest "FSTAR_HOME is not set; the proof leg names the prover"
              | home ->
                  // The proof leg's own resolution: every pinned release, on every OS, lays the
                  // prover out as `bin/fstar.exe` (proofs/kit/check-proof-leg.ps1).
                  let exe = Path.Combine(home, "bin", "fstar.exe")

                  if not (File.Exists exe) then
                      failtestf "FSTAR_HOME names no prover: %s is absent" exe

                  let dir =
                      Path.Combine(Path.GetTempPath(), "fuaran-core-hostile-fstar-" + string (System.Guid.NewGuid()))

                  let cache = Path.Combine(dir, "cache")
                  Directory.CreateDirectory cache |> ignore

                  try
                      for name, result in admittedHostileFStar () do
                          match result with
                          | Error e -> failtestf "%s refused a vocabulary the check admits: %A" name e
                          | Ok emitted ->
                              let file = Path.Combine(dir, name + ".fst")
                              File.WriteAllText(file, emitted)

                              let checkedBy =
                                  ChildProcess.argv
                                      exe
                                      [ "--z3rlimit"
                                        "40"
                                        "--quake"
                                        "3"
                                        "--report_assumes"
                                        "error"
                                        "--cache_checked_modules"
                                        "--cache_dir"
                                        cache
                                        "--include"
                                        dir
                                        "--include"
                                        Snapshots.repoFile "proofs"
                                        file ]
                                  |> ChildProcess.run

                              match checkedBy with
                              | Error why -> failtestf "%s: the prover did not run: %s" name why
                              | Ok out ->
                                  let said = out.Stdout + out.Stderr
                                  let tail = said.Substring(max 0 (said.Length - 2000))
                                  Expect.equal out.Exit 0 (sprintf "%s verifies: %s" name tail)
                                  Expect.stringContains said ("Verified module: " + name) (name + " is verified")
                  finally
                      try
                          Directory.Delete(dir, true)
                      with _ ->
                          ()
          }

          // Revision 877 — the declaration check refuses the discriminator, so no backend is handed it.
          test "a hostile discriminator is refused by the declaration check" {
              let disc = "ty\"pe\n__INJECTED__();"

              let idl =
                  { small with
                      Wire =
                          { WireShape.Default with
                              Discriminator = disc } }

              Expect.exists
                  (checkFaults idl)
                  (fun f ->
                      f.Contains "the discriminator key must not contain quotes, backslashes or control characters")
                  "the check refuses it by name"
          }

          test "go-red: a hostile VEnum is refused by the F# scaffold and escaped by the TypeScript one" {
              match Gen.fsharpValue (checkedOf small) (TEnum "Level") (VEnum payload) with
              | Ok src -> failtestf "the F# scaffold emitted a wire string the enum does not admit: %s" src
              | Error _ -> ()

              // Admitted by the enum: F# writes the HOST case, TypeScript an escaped literal.
              match Gen.fsharpValue (checkedOf admittedHostile) (TEnum "Level") (VEnum payload) with
              | Ok src ->
                  Expect.equal
                      src
                      "(Ok(Level.Low) : Result<_, Fuaran.Core.DecodeError>)"
                      "the host case, never the wire text"
              | Error e -> failtestf "the F# scaffold refused an admitted value: %A" e

              match Gen.typescriptValue (checkedOf admittedHostile) (TEnum "Level") (VEnum payload) with
              | Ok src ->
                  Expect.equal src (SourceLit.tsString payload) "the escaped literal"
                  expectNoInjection "TypeScript value" src
              | Error e -> failtestf "the TypeScript scaffold refused an admitted value: %A" e
          }

          test "the scaffold writes a whole float at a float slot as a float literal" {
              match
                  Gen.fsharpValue (checkedOf small) TFloat (VInt 2),
                  Gen.fsharpValue (checkedOf small) TFloat (VFloat 2.0)
              with
              | Ok a, Ok b ->
                  Expect.equal a "(Ok(2.0) : Result<_, Fuaran.Core.DecodeError>)" "an int-authored float"
                  Expect.equal b "(Ok(2.0) : Result<_, Fuaran.Core.DecodeError>)" "a whole float"
              | r -> failtestf "refused: %A" r

              match Gen.fsharpValue (checkedOf small) TFloat (VFloat nan) with
              | Ok src -> failtestf "a non-finite float has no F# literal, yet emitted %s" src
              | Error _ -> ()
          }

          test "go-red: the emitters hold no hand-rolled splice of text into a literal" {
              // The lexical half of the acceptance: a quote pasted around an interpolated
              // value, or a quoted `%s`/`%A` inside an escaped literal, is exactly the shape
              // every raw splice this phase removed had. The retired escapers are gone too,
              // so a second escaper cannot quietly grow back beside `SourceLit`.
              let shapes =
                  [ "a quote pasted before a splice", Regex("\"\\\\\"\"\\s*\\+")
                    "a quote pasted after a splice", Regex("\\+\\s*\"\\\\\"\"")
                    "a %s inside an escaped literal", Regex("\\\\\"[^\"\\\\]*%[sA][^\"\\\\]*\\\\\"")
                    "a retired escaper", Regex("\\b(fsAttrStr|fsDefaultStr|tsSourceStr|fsStringLit)\\b") ]

              let offences =
                  [ for rel in
                        // Revision 293 — the emitters live under `Emit/` behind the `Gen.fs` facade.
                        [ "src/Fuaran.Core.Idl.Codegen/Gen.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/Core.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/Decl.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/Annotations.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/FSharpTypes.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/FSharpDefaults.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/FSharpDerive.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/FSharpCodec.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/JsonSchema.fs"
                          // Revision 388 — the TypeScript backend is three files.
                          "src/Fuaran.Core.Idl.Codegen/Emit/TypeScriptCodec.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/TypeScriptDeclarations.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/TypeScriptDerived.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/Scaffold.fs"
                          // Revision 524 — the traversals the backends print through, and the
                          // template reader.
                          "src/Fuaran.Core.Idl.Codegen/Emit/Printer.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/Template.fs"
                          "src/Fuaran.Core.Idl.Codegen/Emit/DeriveTraversal.fs"
                          // Revision 524 — the F* target is four internal modules behind its facade.
                          "src/Fuaran.Core.Idl.Codegen/FStar/Model.fs"
                          "src/Fuaran.Core.Idl.Codegen/FStar/Vocabulary.fs"
                          "src/Fuaran.Core.Idl.Codegen/FStar/Proofs.fs"
                          "src/Fuaran.Core.Idl.Codegen/FStar/Vectors.fs"
                          "src/Fuaran.Core.Idl.Codegen/FStar.fs" ] do
                        let lines = File.ReadAllLines(Snapshots.repoFile rel)

                        for i in 0 .. lines.Length - 1 do
                            for what, rx in shapes do
                                if rx.IsMatch lines[i] then
                                    sprintf "%s:%d — %s: %s" rel (i + 1) what (lines[i].Trim()) ]

              Expect.isEmpty offences "no raw splice in an emitter"
          } ]

[<Tests>]
let codecTotalityTests =
    testList
        "Revision 292 — a total codec"
        [ test "the transparent bare-value arm refuses an arity mismatch rather than throwing" {
              match
                  noThrow "Decode.value" (fun () ->
                      Decode.value MiniIdl.miniIdl (TUnion("TextSource", [ TStr ])) (JStr "x"))
              with
              | Some(Error e) -> Expect.stringContains e "type args" "named as an arity refusal"
              | other -> failtestf "expected a refusal, got %A" other
          }

          test "a non-finite float inside a verbatim json value is refused by name; at a float slot it is §7's token" {
              match
                  Encode.encode
                      small
                      (VNode("n", "Shaped", [ "shape", VRecord [ "w", VInt 1 ]; "extra", VJson(JArr [ JFloat nan ]) ]))
              with
              | Ok wire -> failtestf "a NaN inside json encoded as %s" wire
              | Error e ->
                  Expect.stringContains e "NaN" "the token"
                  Expect.stringContains e "$[0]" "the path"

              match Encode.encode small (VNode("n", "Note", [ "text", VStr "t"; "ratio", VFloat nan ])) with
              | Ok wire -> Expect.stringContains wire "\"ratio\":\"NaN\"" "the §7 sentinel at a float slot"
              | Error e -> failtestf "a NaN at a float slot was refused: %s" e
          }

          test "an ill-formed string is refused at encode, naming its path" {
              match Encode.encode small (VNode("n", "Note", [ "text", VStr("a" + lone 0xD800) ])) with
              | Ok wire -> failtestf "a lone surrogate encoded as %s" wire
              | Error e -> Expect.stringContains e "ill-formed" "named"
          }

          test "omit-at-default compares in the slot's value space" {
              let wire (ratio: IdlValue) =
                  match Encode.encode small (VNode("n", "Note", [ "text", VStr "t"; "ratio", ratio ])) with
                  | Ok w -> w
                  | Error e -> failtestf "refused: %s" e

              Expect.equal (wire (VFloat 2.0)) (wire (VInt 2)) "one value, one encoding"
              Expect.isFalse ((wire (VFloat 2.0)).Contains "ratio") "a float equal to the int default is AT the default"
              Expect.stringContains (wire (VFloat 2.5)) "\"ratio\":2.5" "a different value is emitted"
          }

          test "Decode, Encode and Sample raise no exception over the adversarial vocabulary corpus" {
              for name, _, idl in adversarial do
                  let tags = idl.Kinds |> List.map _.Tag

                  match noThrow (name + ": trySampleNodes") (fun () -> Sample.trySampleNodes idl tags 7 24) with
                  | Some(Ok vs) ->
                      for v in vs do
                          match noThrow (name + ": encode") (fun () -> Encode.encode idl v) with
                          | Some(Ok w) -> noThrow (name + ": decode") (fun () -> Decode.decode idl w) |> ignore
                          | _ -> ()
                  | _ -> ()

                  for text in
                      [ "{}"
                        "{\"id\":\"n\",\"kind\":{\"$type\":\"Bad\",\"x\":\"q\"}}"
                        "\"bare\""
                        "[1,2]" ] do
                      noThrow (name + ": decode " + text) (fun () -> Decode.decode idl text) |> ignore

                      noThrow (name + ": decodeOp " + text) (fun () -> Decode.decodeOp idl text)
                      |> ignore
          } ]

[<Tests>]
let samplerTotalityTests =
    testList
        "Revision 292 — a total sampler"
        [ test "nothing to cycle over, or a tag naming no kind, is a typed refusal" {
              match Sample.trySampleNodes small [] 1 3 with
              | Error r -> Expect.stringContains r.Describe "kind tags" "named"
              | Ok vs -> failtestf "sampled %A from no tags" vs

              match Sample.trySampleNodes small [ "Nope" ] 1 3 with
              | Error r -> Expect.stringContains r.At "Nope" "named"
              | Ok vs -> failtestf "sampled %A for an undeclared kind" vs
          }

          test "an empty enum or union, or a type with no finite value, is refused rather than divided by" {
              let emptyEnum =
                  { small with
                      Enums = [ Declare.enumOf "Level" [] ] }
                  |> withKinds [ kind "E" [ f "l" (TEnum "Level") Required ] ]

              let selfRecord =
                  { small with
                      Records =
                          [ { Name = "Loop"
                              Params = []
                              Fields = [ f "next" (TRecord("Loop", [])) Required ]
                              Annotations = Annotations.Empty
                              Inline = false } ] }
                  |> withKinds [ kind "L" [ f "l" (TRecord("Loop", [])) Required ] ]

              for name, idl, tag in [ "empty enum", emptyEnum, "E"; "self-referential record", selfRecord, "L" ] do
                  match noThrow name (fun () -> Sample.trySampleNodes idl [ tag ] 3 4) with
                  | Some(Error _) -> ()
                  | other -> failtestf "%s: expected a refusal, got %A" name other
          }

          test "every drawn value encodes: two type parameters bind by name, presence rules hold everywhere" {
              // The sampler's own substitution mapped EVERY variable to the first argument, so
              // `Pair<string, int>` drew `b` as a string and the encoder refused the vector.
              let ops =
                  [ kind "Edit" [ f "newKind" TKind Required; f "note" TStr Optional ]
                    kind "Batch" [ f "ops" (TList TOp) Required ] ]

              let idl =
                  { small with Ops = ops }
                  |> withKinds [ kind "Holder" [ f "k" TKind Required; f "op" TOp Required ] ]

              Expect.isEmpty (Declare.errors idl) "the vocabulary is well-formed"
              let tags = idl.Kinds |> List.map _.Tag

              match Sample.trySampleNodes idl tags 292 400 with
              | Error r -> failtestf "refused: %s" r.Describe
              | Ok vs ->
                  for v in vs do
                      match Encode.encode idl v with
                      | Ok w ->
                          match Decode.decode idl w |> Result.bind (Encode.encode idl) with
                          | Ok w2 -> Expect.equal w2 w "decode >> encode is the identity"
                          | Error e -> failtestf "the drawn vector did not round-trip: %s (%s)" e w
                      | Error e -> failtestf "the sampler drew a value the encoder refuses: %s — %A" e v

                  // An Optional field of a bare kind is sometimes absent and sometimes present.
                  let editNotes =
                      vs
                      |> List.choose (function
                          | VNode(_, "Holder", fs) ->
                              match List.tryFind (fun (n, _) -> n = "op") fs with
                              | Some(_, VUnion("Edit", efs)) ->
                                  Some(List.exists (fun (n, v) -> n = "note" && v <> VAbsent) efs)
                              | _ -> None
                          | _ -> None)

                  Expect.contains editNotes true "an optional op field is drawn present"
                  Expect.contains editNotes false "an optional op field is drawn absent"
          }

          // Revision 495 — `encode` wrote a map carrying one key twice as an object carrying one member
          // twice, which `decode` refuses: `decode (encode v)` was undefined on a value `encode`
          // accepted. Refused now, by name and at the path, as the guarded renderers refuse it.
          test "encode refuses a repeated key by name at its path, and decode reads every value encode writes" {
              let idl =
                  small
                  |> withKinds [ kind "Bag" [ f "m" (TMap TInt) Required; f "x" TJson Optional ] ]

              Expect.isEmpty (Declare.errors idl) "the vocabulary is well-formed"

              let bag (m: (string * IdlValue) list) (x: IdlValue) =
                  VNode("b1", "Bag", [ "m", VMap m; "x", x ])

              let refused (what: string) (v: IdlValue) (path: string) (key: string) =
                  match Encode.encode idl v with
                  | Error e ->
                      Expect.stringContains e "repeated" (what + ": the class")
                      Expect.stringContains e ("\"" + key + "\"") (what + ": the key, by name")
                      Expect.stringContains e path (what + ": the path")
                  | Ok w -> failtestf "%s: encoded as %s, which decode refuses as %A" what w (Decode.decode idl w)

              refused "a map key twice" (bag [ "k", VInt 1; "k", VInt 2 ] VAbsent) "$[\"kind\"][\"m\"]" "k"
              // not adjacent as authored: the sort brings them together, the scan finds them anyway
              refused
                  "a map key twice, apart"
                  (bag [ "k", VInt 1; "j", VInt 3; "k", VInt 1 ] VAbsent)
                  "$[\"kind\"][\"m\"]"
                  "k"

              refused
                  "a verbatim json member twice"
                  (bag [] (VJson(JObj [ "q", JInt 1; "q", JInt 1 ])))
                  "$[\"kind\"][\"x\"]"
                  "q"

              // The law, over values `encode` accepts: every accepted value's wire decodes, and
              // re-encodes to the same bytes. The refused values above are its go-red side.
              for v in
                  [ bag [ "k", VInt 1; "j", VInt 2 ] VAbsent
                    bag [] (VJson(JObj [ "q", JInt 1; "r", JArr [ JObj [ "q", JInt 2 ] ] ]))
                    bag [ "k", VInt 1; "j", VInt 2; "k", VInt 1 ] VAbsent
                    bag [] (VJson(JArr [ JObj [ "q", JInt 1; "q", JInt 2 ] ])) ] do
                  match Encode.encode idl v with
                  | Ok w ->
                      match Decode.decode idl w |> Result.bind (Encode.encode idl) with
                      | Ok w2 -> Expect.equal w2 w "decode >> encode is the identity"
                      | Error e -> failtestf "encode wrote %s, which does not round-trip: %s" w e
                  | Error e -> Expect.stringContains e "repeated" "the only refusal here is the repeated member"
          } ]
