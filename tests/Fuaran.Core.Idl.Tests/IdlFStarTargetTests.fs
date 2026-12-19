module Fuaran.Core.Tests.IdlFStarTargetTests

open System.IO
open System.Text.RegularExpressions
open Expecto
open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types
open Fuaran.Core.Tests.FStarModels

// ---------------------------------------------------------------------------
// Revision 150 — the F* PROOF-MODEL target, and the GENERATION DIFF that holds each committed
// `proofs/<M>.fst` model to a fresh generation from the vocabulary it is generated from.
//
// The diff is the same discipline the proof leg already applies to the extracted oracle —
// `proofs/oracle/<M>.fs` must be byte-identical to a fresh extraction of `<M>.fst`, or the
// oracle the suite runs is not the model the theorem is about. Here the pair is one step
// further up: a committed model must be byte-identical to a fresh generation from its
// vocabulary, or the vocabulary the theorem is about is not the one this repository
// certifies the backend on. A vocabulary that moves without a regeneration is VOCABULARY
// DRIFT and this is where it is caught.
//
// Revision 173 — WHICH vocabulary, and why it is no longer the pinned corpus's `idl.json`.
// Until 173 the one generated model was the UI vocabulary's, read from the shared corpus:
// a domain's proof running in the substrate's CI, which D14 (and Revision 114, completing it
// for the F# backend) had already ruled out for `tests/`. The generation source is now the
// CERTIFICATION SET — the engine's own reference vocabulary (`ReferenceIdl.refIdl`) and the
// two vendored non-UI samples — the same set `IdlCertificationTests` certifies the F# and
// TypeScript backends over. What the leg proves is therefore the F* BACKEND, and the corpus
// read has left this file entirely: nothing here resolves `SiblingCorpus`, so the leg is
// not gated on a sibling clone and `render fstar` takes its vocabulary from this project.
// A domain proves its OWN vocabulary in its own repository with the same generator; the
// UI vocabulary's model, proofs and cost are `ref-1754`'s, the proof kit's first adopter.
//
// It lives in the Expecto suite rather than in `check.ps1`'s PowerShell because the
// generator is F#: the leg invokes it under the `Proofs.Vocabulary` filter, beside the two
// families it already runs, and the repository gate runs it with everything else.
// ---------------------------------------------------------------------------

/// A minimal vocabulary with one kind, used by the refusal cases. Written by hand rather
/// than cut down from a certification vocabulary, so a change there cannot quietly make a
/// refusal case stop exercising the construct it is about.
let private tinyIdl (fieldType: IdlType) (opt: Optionality) : Idl =
    { Kinds =
        [ { Tag = "Only"
            Category = "Display"
            Fields =
              [ { Name = "member"
                  Type = fieldType
                  Opt = opt
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty } ]
            Annotations = Annotations.Empty } ]
      Unions = []
      Enums = []
      Records = []
      Defaults = []
      NodeFields = []
      Ops = []
      Wire = WireShape.Default
      // Revision 180 — this was `{ HardenPolicy.Default with TransparentUnions = [] }`:
      // an override that existed only to drop the default's one entry. With the
      // default retired the override has nothing to say, and the vocabulary declares
      // outright what it always meant — no gated kind, no transparent case.
      Harden = HardenPolicy.Undeclared
      Contracts = [] }

/// Revision 877 — the refusal a vocabulary the declaration check refuses meets: the check's own, its first
/// fault in one sentence. No entry of the target is handed such a vocabulary.
let private checkRefusal (idl: Idl) : string =
    match Declare.check idl with
    | Ok _ -> failtest "the declaration check admits the vocabulary, so the premise of this case moved"
    | Error faults -> sprintf "the declaration check refuses (%s)" (VocabularyFault.describe faults.Head)

/// What a vocabulary meets on its way to a model of `tags`: the check's refusal where it refuses the
/// vocabulary, else the target's own verdict.
let private verdictOf (idl: Idl) (tags: string list) : string option =
    match Declare.check idl with
    | Error _ -> Some(checkRefusal idl)
    | Ok vocabulary ->
        match FStarTarget.vocabularyModule "M" vocabulary tags with
        | Ok _ -> None
        | Error e -> Some(CodegenError.describe e)

let private refusalOf (t: IdlType) =
    verdictOf (tinyIdl t Required) [ "Only" ]

/// Revision 525 — a hosted slot with the given declared wire form and format (Revision 252).
let private hostedAt (wire: IdlType option) (format: HostedFormat option) : IdlType =
    THosted
        { Refusal = Fuaran.Core.Idl.HostedRefusal.Sentence
          FSharp = "System.DateOnly"
          Encode = "encDate"
          Decode = "decDate"
          Wire = wire
          Format = format }

// ---------------------------------------------------------------------------
// Revision 168 — reading the SHAPE of an emitted proof script. The pins below are over the
// text the emitter produces, so these read it the way a reader does: by the lemma heads.
// ---------------------------------------------------------------------------

/// The proof script over a vocabulary, every expressible kind selected, or a failed test.
let private proofsOver (idl: Idl) : string =
    match FStarTarget.proofsModule "MP" "M" (checkedOf idl) (selection idl) with
    | Ok text -> text
    | Error e -> failtestf "the target refused the vocabulary: %s" (CodegenError.describe e)

/// Every round-trip lemma head in emission order: its keyword (`let rec` / `and` / `let`)
/// and its name.
let private lemmaHeads (proofs: string) : (string * string) list =
    [ for m in Regex.Matches(proofs, @"(?m)^(let rec|and|let) (rt_[A-Za-z0-9_]+) ") ->
          m.Groups[1].Value, m.Groups[2].Value ]

/// Revision 168's presence-PATTERN lemmas — `…__p<bits>`, one per 2^k pattern. Revision 182 retired
/// the shape; this reader survives so the exponential count can be asserted ABSENT rather than
/// merely not looked for.
let private patternLemmas (proofs: string) : string list =
    lemmaHeads proofs
    |> List.map snd
    |> List.filter (fun n -> Regex.IsMatch(n, @"__p[01]+$"))

/// Revision 182's presence LOOKUP lemmas — `lk_<T>__<Ctor>__<member>` for a member that is always
/// emitted, `…__present` / `…__absent` for a conditional one. They are NOT in the mutual family,
/// so they are plain `let` and carry no `decreases`.
let private lookupLemmas (proofs: string) : string list =
    [ for m in Regex.Matches(proofs, @"(?m)^let (lk_[A-Za-z0-9_]+) ") -> m.Groups[1].Value ]

/// The scoped fuel one lookup lemma is pushed under, or a failed test.
let private lookupFuelOf (name: string) (proofs: string) : int =
    let m =
        Regex.Match(
            proofs,
            @"#push-options ""--fuel (\d+) --ifuel \d+""\s*\r?\nlet "
            + Regex.Escape name
            + " "
        )

    Expect.isTrue m.Success (sprintf "%s is pushed under its own --fuel" name)
    int m.Groups[1].Value

/// The constructor arms of one type's family — `rt_<T>__<Ctor>` — by constructor label.
let private armLemmas (family: string) (proofs: string) : string list =
    lemmaHeads proofs
    |> List.map snd
    |> List.choose (fun n ->
        let m = Regex.Match(n, "^" + Regex.Escape family + @"__([A-Za-z0-9]+)$")
        if m.Success then Some m.Groups[1].Value else None)

/// The right-hand sides of one lemma's `match` arms, trimmed — what the lemma proves with.
let private bodyOf (name: string) (proofs: string) : string list =
    let start = proofs.IndexOf(sprintf " %s (#num #flt: eqtype)" name)
    Expect.isTrue (start >= 0) (sprintf "the script declares %s" name)
    let rest = proofs.Substring(start)
    let stop = Regex.Match(rest.Substring(1), @"(?m)^(and|let) ")

    let text =
        if stop.Success then
            rest.Substring(0, stop.Index + 1)
        else
            rest

    [ for m in Regex.Matches(text, @"(?m)^  \| .*? -> (.+)$") -> m.Groups[1].Value.Trim() ]

/// How many conditional members one lemma's `requires` pins — one `None?` / `Some?` per optional
/// member, one equality (or its negation) per omit-at-default member. Revision 168's pattern lemmas
/// pinned ALL of them; Revision 182's lookup lemmas pin exactly the ONE the lemma is about, which is
/// the whole difference between 2^k lemmas and 2k.
let private conditionalsPinned (name: string) (proofs: string) : int =
    let m =
        Regex.Match(
            proofs,
            Regex.Escape name
            + @" \(#num #flt: eqtype\) \(x: [^)]+\) : Lemma \(requires \((.*?)\)\) \(ensures"
        )

    Expect.isTrue m.Success (sprintf "%s carries a `requires`" name)
    Regex.Matches(m.Groups[1].Value, @"None\? |Some\? |not \(f[0-9]+ = |(?<!not \()f[0-9]+ = ").Count

/// The conditional (optional or omit-at-default) members of a field list, host-only excluded.
let private conditionalCount (fs: IdlField list) =
    fs
    |> List.filter (fun f ->
        match f.Opt with
        | Optional
        | OmitDefault _ -> true
        | Required
        | HostOnly -> false)
    |> List.length

/// How many LOOKUP lemmas one constructor's field list should produce under Revision 182's shape:
/// nothing at all below the split threshold; otherwise one per entry from the FIRST conditional
/// member in key order onwards, doubled for a conditional one. That is `2k + r'`, where `r'` is
/// the always-emitted entries that sort after the first conditional — the entries BEFORE it are
/// reached by `find_field` without meeting a branch and need no lemma.
///
/// `placed` are the FIXED keys the declared shape puts in the constructor's object beside the
/// members (Revision 293): the discriminator on a kind or union case, `id` and `kind` on the nested
/// node. Under `Sorted` order they are merged among the members, and one that sorts after the
/// first conditional member is an always-emitted entry there — read by the decoder, so looked
/// up by a lemma exactly as a required member in that position is. Under `Declared` order they
/// lead the object and never need one. The vocabularies this helper is applied to are `Sorted`.
///
/// Note the arithmetic against the phase's own `2k + 1`: that figure counted the conditional
/// members and the constructor's own round-trip lemma, and passed over the always-emitted members
/// whose key the conditionals before them move. Both numbers are pinned below.
let private expectedLookupCount (placed: string list) (fs: IdlField list) : int =
    let conditional (f: IdlField) =
        match f.Opt with
        | Optional
        | OmitDefault _ -> true
        | Required
        | HostOnly -> false

    // An entry is `(key, conditional)`; a fixed key is never conditional.
    let sorted =
        (placed |> List.map (fun k -> k, false))
        @ (fs
           |> List.filter (fun f ->
               match f.Opt with
               | HostOnly -> false
               | _ -> true)
           |> List.map (fun f -> f.Name, conditional f))
        |> List.sortWith (fun (a, _) (b, _) -> System.String.CompareOrdinal(a, b))

    if conditionalCount fs < FStarTarget.presenceSplitAt then
        0
    else
        let start = sorted |> List.findIndex snd

        sorted |> List.skip start |> List.sumBy (fun (_, c) -> if c then 2 else 1)

/// A vocabulary at the SCALE Revision 150 measured the one-lemma shape failing at — the UI
/// vocabulary's node envelope carried five optional members and its widest kind eleven members
/// with five conditional — under neutral names and scalar members, so the pin is about the
/// emitted shape and nothing else. Never checked by a prover here.
///
/// Revision 182 added `Grid`: SIXTEEN conditional members, the width `ref-1754` measured its
/// `DataGrid` at, where Revision 168's per-pattern split emitted 65,536 lemmas for that one kind.
/// It is the scale the linear shape exists for, and the pin below is what says the exponential
/// count is gone rather than merely smaller.
let private uiScaleIdl: Idl =
    let field name t opt =
        { Name = name
          Type = t
          Opt = opt
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = Annotations.Empty }

    let kind tag fields =
        { Tag = tag
          Category = "Display"
          Fields = fields
          Annotations = Annotations.Empty }

    { Kinds =
        [ kind "Leaf" [ field "text" TStr Required ]
          kind "Branch" [ field "children" (TList TNode) Required; field "title" TStr Optional ]
          kind
              "Wide"
              [ field "a" TStr Required
                field "b" TBool Required
                field "c" (TList TStr) Required
                field "d" TStr Required
                field "e" TBool Required
                field "f" (TList TNode) Required
                field "g" TStr Optional
                field "h" TBool Optional
                field "i" (TList TStr) Optional
                field "j" TStr (OmitDefault(VStr "x"))
                field "k" TBool (OmitDefault(VBool false)) ]
          // `Grid` — sixteen conditional members, `ref-1754`'s `DataGrid` width. The one
          // always-emitted member is named so it sorts AFTER every conditional one, which is the
          // `DataGrid` shape and is also what makes this kind's lookup count exactly `2k + 1`.
          kind
              "Grid"
              ([ for i in 0..15 -> field (sprintf "c%02d" i) TStr Optional ]
               @ [ field "rows" (TList TNode) Required ]) ]
      Unions = []
      Enums = []
      Records = []
      Defaults = []
      NodeFields =
        [ field "hidden" TBool Optional
          field "label" TStr Optional
          field "role" TStr Optional
          field "state" TStr Optional
          field "style" TStr Optional ]
      Ops = []
      Wire = WireShape.Default
      // Revision 180 — this was `{ HardenPolicy.Default with TransparentUnions = [] }`:
      // an override that existed only to drop the default's one entry. With the
      // default retired the override has nothing to say, and the vocabulary declares
      // outright what it always meant — no gated kind, no transparent case.
      Harden = HardenPolicy.Undeclared
      Contracts = [] }

/// Revision 204 — the synthetic vocabulary Revision 182's probe measured the MODEL at: one kind, `Grid`,
/// carrying `k` optional string members and one always-emitted member that sorts after them.
/// The `vocabulary-generated-model` row records the prover's verdict on it; the pin below is
/// about the emitted text alone.
let private gridAt (k: int) : Idl =
    let field name t opt =
        { Name = name
          Type = t
          Opt = opt
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = Annotations.Empty }

    { uiScaleIdl with
        Kinds =
            [ { Tag = "Grid"
                Category = "Display"
                Fields =
                  [ for i in 0 .. k - 1 -> field (sprintf "c%02d" i) TStr Optional ]
                  @ [ field "rows" (TList TNode) Required ]
                Annotations = Annotations.Empty } ]
        NodeFields = [] }

/// Revision 256 — a SUFFIXED constructor (two or more conditional members, so its links apply the
/// per-slot option encoders of Revision 222) carrying an omit-at-default member of every slot whose
/// encoder is a member of the encoder's mutual family: a list, a map, a record and a union, each
/// at its declared default. `flag` is the leaf control — a scalar default, whose wrapper was
/// never at fault — and `note` is an optional member beside them. The list's element is a node,
/// so the vocabulary is a tree and not a flat record. Written by hand, not cut down from a
/// consumer's vocabulary: `ref-1860` met the defect at `Embed.permissions` (a list of an enum,
/// defaulting to `[]`), and every slot below fails the pinned prover the same way against the
/// 0.31.0 emitter — measured one slot per run, `Error 19 ... Failed to prove: v << v`.
let private defaultedFamilyIdl: Idl =
    let field name t opt =
        { Name = name
          Type = t
          Opt = opt
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = Annotations.Empty }

    { uiScaleIdl with
        Kinds =
            [ { Tag = "Holder"
                Category = "Display"
                Fields =
                  [ field "items" (TList TNode) (OmitDefault(VList []))
                    field "at" (TRecord("Pt", [])) (OmitDefault(VRecord [ "x", VStr "o" ]))
                    field "src" (TUnion("Src", [])) (OmitDefault(VUnion("Lit", [ "text", VStr "" ])))
                    field "flag" TBool (OmitDefault(VBool false))
                    field "note" TStr Optional ]
                Annotations = Annotations.Empty }
              { Tag = "Leaf"
                Category = "Display"
                Fields = [ field "text" TStr Required ]
                Annotations = Annotations.Empty } ]
        Records =
            [ { Name = "Pt"
                Params = []
                Fields = [ field "x" TStr Required ]
                Annotations = Annotations.Empty
                Inline = false } ]
        Unions =
            [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                Name = "Src"
                Params = []
                Cases =
                  [ { Hosted = None
                      Tag = "Lit"
                      Fields = [ field "text" TStr Required ]
                      Annotations = Annotations.Empty } ]
                Annotations = Annotations.Empty
                Discrimination = UnionDiscrimination.Tagged } ]
        NodeFields = [] }

/// The model text over a vocabulary, every expressible kind selected, or a failed test.
let private modelOver (idl: Idl) : string =
    match FStarTarget.vocabularyModule "M" (checkedOf idl) (selection idl) with
    | Ok text -> text
    | Error e -> failtestf "the target refused the vocabulary: %s" (CodegenError.describe e)

/// One constructor's encoder arm in a model — the line after its `| C__vkind__<Kind> …` head.
let private encoderArm (tag: string) (model: string) : string =
    let lines = (lf model).Split('\n')

    let head =
        lines
        |> Array.findIndex (fun l -> l.StartsWith(sprintf "  | C__vkind__%s " tag) && l.TrimEnd().EndsWith "->")

    lines[head + 1]

// ---------------------------------------------------------------------------
// Revision 878 (DECISIONS.md D303.2) — a presence condition the declaration check admits reads a sibling
// that every constructor of its holder holds as a member of its own, so the model states its
// refinement over that member. The draw plants one condition a vocabulary, over each kind of sibling
// a holder can declare and from each place a member can stand, and asks the check; each vocabulary it
// admits is modelled and its constructors read.
// ---------------------------------------------------------------------------

/// What a drawn condition reads: the sibling the holder declares under the name it names, or, for the
/// last three, where the conditioned member stands.
type private ConditionShape =
    | OverOptional
    | OverDefaulted
    | OverRequired
    | OverInlineRecord
    | OverKeyedUnion
    | OverHostOnly
    | OverConditional
    | OverUndeclared
    | OverItself
    | OverInlineRecordMember
    | OverKeyedCaseMember
    | WithinInlineRecord
    | WithinKeyedCase
    | HoldingInlineRecord

let private conditionShapes =
    [ OverOptional
      OverDefaulted
      OverRequired
      OverInlineRecord
      OverKeyedUnion
      OverHostOnly
      OverConditional
      OverUndeclared
      OverItself
      OverInlineRecordMember
      OverKeyedCaseMember
      WithinInlineRecord
      WithinKeyedCase
      HoldingInlineRecord ]

/// The shapes whose condition the check admits: over a plain, unconditional, wire-visible sibling.
let private admissibleShapes = set [ OverOptional; OverDefaulted; OverRequired ]

let private plainField (name: string) (t: IdlType) (opt: Optionality) : IdlField =
    { Name = name
      Type = t
      Opt = opt
      Aliases = []
      Keyed = false
      Presence = None
      Annotations = Annotations.Empty }

/// One draw's conditioned member `m` and the holder's other fields: the sibling the shape names, and
/// each other kind of sibling at even odds. The condition's form, the sibling's type and the
/// optionality of `m` and of the keyed union are drawn too.
let private drawHolder (shape: ConditionShape) (r: ConfRng.T) =
    let pick (n: int) (r: ConfRng.T) = ConfRng.intBelow n r
    let isBool, r = pick 2 r
    let form, r = pick 3 r
    let mOpt, r = pick 3 r
    let keyedOpt, r = pick 2 r
    let mask, r = pick 128 r

    let t, equal, deflt =
        if isBool = 0 then
            TBool, VBool true, VBool false
        else
            TStr, VStr "v", VStr "z"

    let sibling, needs =
        match shape with
        | OverOptional -> "opt", [ "opt" ]
        | OverDefaulted -> "def", [ "def" ]
        | OverRequired -> "req", [ "req" ]
        | OverInlineRecord -> "inl", [ "inl" ]
        | OverKeyedUnion -> "ku", [ "ku" ]
        | OverHostOnly -> "host", [ "host" ]
        | OverConditional -> "cond", [ "cond"; "opt" ]
        | OverUndeclared -> "nosuch", []
        | OverItself -> "m", []
        | OverInlineRecordMember
        | WithinInlineRecord -> "x", [ "inl" ]
        | OverKeyedCaseMember
        | WithinKeyedCase -> "ka", [ "ku" ]
        | HoldingInlineRecord -> "opt", [ "opt" ]

    let condition =
        match form with
        | 0 -> WhenPresent sibling
        | 1 -> WhenAbsent sibling
        | _ -> WhenEquals(sibling, equal)

    let m =
        { plainField "m" TStr ([ Optional; OmitDefault(VStr "w"); Required ][mOpt]) with
            Presence = Some condition }

    let host =
        { FSharp = "obj -> unit"
          TypeScript = "() => void"
          Placeholder = "ignore" }

    let decoys =
        [ "opt", plainField "opt" t Optional
          "def", plainField "def" t (OmitDefault deflt)
          "req", plainField "req" t Required
          "inl", plainField "inl" (TRecord("Inl", [])) Required
          "ku", plainField "ku" (TUnion("Ku", [])) (if keyedOpt = 0 then Optional else Required)
          "host", plainField "host" (TFn host) HostOnly
          "cond",
          { plainField "cond" t Optional with
              Presence = Some(WhenPresent "opt") } ]

    // The conditional decoy reads `opt`, so it brings `opt` with it: no draw is refused for a decoy.
    let chosen =
        decoys
        |> List.indexed
        |> List.filter (fun (i, (name, _)) -> List.contains name needs || (mask >>> i) &&& 1 = 1)
        |> List.map (snd >> fst)

    let chosen =
        if List.contains "cond" chosen then
            "opt" :: chosen
        else
            chosen

    let decoys =
        decoys
        |> List.filter (fun (name, _) -> List.contains name chosen)
        |> List.map snd

    (m, decoys), r

/// One drawn vocabulary: its shape, the holder (0 a kind, 1 a record a kind holds, 2 a tagged case a
/// kind holds) and the vocabulary, whose one kind is `K`.
let private drawCondition (r: ConfRng.T) : (ConditionShape * int * Idl) * ConfRng.T =
    let shapeAt, r = ConfRng.intBelow conditionShapes.Length r
    let shape = conditionShapes[shapeAt]
    let owner, r = ConfRng.intBelow 3 r
    let (m, decoys), r = drawHolder shape r
    let at, r = ConfRng.intBelow (decoys.Length + 1) r

    let declares (name: string) =
        decoys |> List.exists (fun f -> f.Name = name)

    let within (s: ConditionShape) = if shape = s then [ m ] else []

    let holder =
        match shape with
        | WithinInlineRecord
        | WithinKeyedCase -> decoys
        | HoldingInlineRecord ->
            List.insertAt
                at
                { m with
                    Type = TRecord("Held", [])
                    Opt = Required }
                decoys
        | _ -> List.insertAt at m decoys

    let record (name: string) (inlined: bool) (fields: IdlField list) : IdlRecord =
        { Name = name
          Params = []
          Fields = fields
          Annotations = Annotations.Empty
          Inline = inlined }

    let case (tag: string) (fields: IdlField list) : IdlUnionCase =
        { Tag = tag
          Fields = fields
          Annotations = Annotations.Empty
          Hosted = None }

    let union (name: string) (cases: IdlUnionCase list) (discrimination: UnionDiscrimination) : IdlUnion =
        { Name = name
          Params = []
          Cases = cases
          Annotations = Annotations.Empty
          TagRule = UnionTagRule.CaseName
          Discrimination = discrimination }

    let keyed =
        UnionDiscrimination.ByPresence
            [ { Case = "A"
                Key = "ka"
                Synthesised = [] }
              { Case = "B"
                Key = "kb"
                Synthesised = [] } ]

    let kindFields =
        match owner with
        | 0 -> holder
        | 1 -> [ plainField "h" (TRecord("Holder", [])) Required ]
        | _ -> [ plainField "t" (TUnion("T", [])) Required ]

    let idl =
        { tinyIdl TStr Required with
            Kinds =
                [ { Tag = "K"
                    Category = "c"
                    Fields = kindFields
                    Annotations = Annotations.Empty } ]
            Records =
                [ if declares "inl" then
                      record "Inl" true (plainField "x" TStr Required :: within WithinInlineRecord)
                  if shape = HoldingInlineRecord then
                      record "Held" true [ plainField "y" TStr Required ]
                  if owner = 1 then
                      record "Holder" false holder ]
            Unions =
                [ if declares "ku" then
                      union
                          "Ku"
                          [ case "A" (plainField "ka" TStr Required :: within WithinKeyedCase)
                            case "B" [ plainField "kb" TStr Required ] ]
                          keyed
                  if owner = 2 then
                      union "T" [ case "C" holder; case "D" [] ] UnionDiscrimination.Tagged ] }

    (shape, owner, idl), r

// ---------------------------------------------------------------------------
// Revision 879 (DECISIONS.md D303.3) — the presence-keyed forms at and past the certified bound, each
// built from the bound's own value, so the cases move with it when a certification run moves it.
// ---------------------------------------------------------------------------

/// A presence-keyed union `U`: one case per key, each its key a required string, with what it synthesises.
let private keyedU (cases: (string * (string * IdlValue) list) list) : IdlUnion =
    { Name = "U"
      Params = []
      Cases =
        [ for key, _ in cases ->
              { Tag = "C" + key
                Fields = [ plainField key TStr Required ]
                Annotations = Annotations.Empty
                Hosted = None } ]
      Annotations = Annotations.Empty
      TagRule = UnionTagRule.CaseName
      Discrimination =
        UnionDiscrimination.ByPresence
            [ for key, s in cases ->
                  { Case = "C" + key
                    Key = key
                    Synthesised = s } ] }

/// A union of `n` cases, none synthesising.
let private ofCases (n: int) =
    keyedU [ for i in 1..n -> sprintf "k%d" i, [] ]

/// A union whose first key, `k1`, the `n` cases after it synthesise, each at a value of its own.
let private synthesisedBy (n: int) =
    keyedU (
        ("k1", [])
        :: [ for i in 2 .. n + 1 -> sprintf "k%d" i, [ "k1", VStr(string i) ] ]
    )

/// Every holder the model names, whether or not the certified bound does.
let private everyHolder: Emit.FStarModel.KeyedHolder list =
    let flags =
        System.Reflection.BindingFlags.Public
        ||| System.Reflection.BindingFlags.NonPublic

    Microsoft.FSharp.Reflection.FSharpType.GetUnionCases(typeof<Emit.FStarModel.KeyedHolder>, flags)
    |> Array.map (fun c ->
        Microsoft.FSharp.Reflection.FSharpValue.MakeUnion(c, [||], flags) :?> Emit.FStarModel.KeyedHolder)
    |> List.ofArray

/// A vocabulary of two kinds: `N`, a string, and `H`, which reaches `u` held by `holder` at its field `k`,
/// with where a refusal names that field.
let private heldBy (holder: Emit.FStarModel.KeyedHolder) (u: IdlUnion) : Idl * string =
    let held = plainField "k" (TUnion(u.Name, [])) Required
    let item = plainField "v" (TVar "T") Required

    let record pars fields : IdlRecord =
        { Name = "R"
          Params = pars
          Fields = fields
          Annotations = Annotations.Empty
          Inline = false }

    let tagged pars fields : IdlUnion =
        { Name = "T"
          Params = pars
          Cases =
            [ for tag, fs in [ "One", fields; "Two", [] ] ->
                  { Tag = tag
                    Fields = fs
                    Annotations = Annotations.Empty
                    Hosted = None } ]
          Annotations = Annotations.Empty
          TagRule = UnionTagRule.CaseName
          Discrimination = UnionDiscrimination.Tagged }

    let field, unions, records, site =
        match holder with
        | Emit.FStarModel.KeyedHolder.Kind -> held, [], [], "kind H.k"
        | Emit.FStarModel.KeyedHolder.Record ->
            plainField "r" (TRecord("R", [])) Required, [], [ record [] [ held ] ], "record R.k"
        | Emit.FStarModel.KeyedHolder.ParameterisedRecord ->
            plainField "r" (TRecord("R", [ TStr ])) Required, [], [ record [ "T" ] [ item; held ] ], "record R.k"
        | Emit.FStarModel.KeyedHolder.Case ->
            plainField "t" (TUnion("T", [])) Required, [ tagged [] [ held ] ], [], "T.One.k"
        | Emit.FStarModel.KeyedHolder.ParameterisedCase ->
            plainField "t" (TUnion("T", [ TStr ])) Required, [ tagged [ "T" ] [ item; held ] ], [], "T.One.k"

    let kind tag fields : IdlKind =
        { Tag = tag
          Category = "c"
          Fields = fields
          Annotations = Annotations.Empty }

    { tinyIdl TStr Required with
        Kinds = [ kind "N" [ plainField "s" TStr Required ]; kind "H" [ field ] ]
        Unions = u :: unions
        Records = records },
    site

/// The target's verdict on `H`, which every entry that models a kind gives alike: the partition, the
/// model module and the proof script, and the proof vocabulary leaves a refused kind out. The other
/// kind, `N`, is modelled.
let private verdictOnH (idl: Idl) : string option =
    let vocabulary = checkedOf idl
    let verdicts = FStarTarget.partition vocabulary
    let verdict = (verdicts |> List.find (fun v -> v.Tag = "H")).Refusal
    Expect.equal (verdicts |> List.find (fun v -> v.Tag = "N")).Refusal None "the partition models the other kind"

    if verdict.IsSome then
        Expect.isFalse (List.contains "H" (FStarTarget.proofKinds vocabulary)) "the proof vocabulary leaves it out"

    for entry in
        [ FStarTarget.vocabularyModuleFrom Provenance.supplied "M" vocabulary [ "H" ]
          FStarTarget.proofsModuleFrom Provenance.supplied "P" "M" vocabulary [ "H" ] ] do
        Expect.equal (Result.isOk entry) verdict.IsNone "every entry models the kind exactly when the partition does"

        match entry, verdict with
        | Error e, Some why -> Expect.equal (CodegenError.describe e) why "and refuses it in the partition's words"
        | _ -> ()

    verdict

[<Tests>]
let idlFStarTargetTests =
    testList
        "Proofs.Vocabulary"
        [

          // ---- the refusals ------------------------------------------------

          // An empty kind selection has no round trip to state: a refusal, never an exception.
          testCase "a proofs module over no kind is a NAMED refusal, not an exception"
          <| fun _ ->
              match FStarTarget.proofsModule "MProofs" "M" (checkedOf MiniIdl.miniIdl) [] with
              | Error(CodegenError.UnmodellableInFStar(what, where)) ->
                  Expect.stringContains what "no kind" "the refusal names the empty selection"
                  Expect.equal where "the kind selection" "and where"
              | other -> failtestf "expected a refusal, got %A" (Result.map String.length other)

          testCase "a tree-op slot is a NAMED refusal, not a dropped member"
          <| fun _ ->
              match refusalOf TOp with
              | None -> failtest "the F* target emitted a model over a slot it cannot express"
              | Some why ->
                  Expect.stringContains why "tree-op" "the refusal names the construct"
                  Expect.stringContains why "kind Only.member" "the refusal names where it was reached"

          testCase "a bare-kind slot is a named refusal"
          <| fun _ ->
              match refusalOf TKind with
              | None -> failtest "the F* target emitted a model over a bare-kind slot"
              | Some why -> Expect.stringContains why "bare kind" "the refusal names the construct"

          testCase "a wire-visible closure is MODELLED as the sentinel it carries, not refused"
          <| fun _ ->
              // The distinction the refusal set turns on: a closure is not *absent* from the
              // wire, it is a constant on it. Modelling it as `unit` is the statement that it
              // carries no information; refusing it would exclude nearly every kind.
              match FStarTarget.vocabularyModule "M" (checkedOf (tinyIdl TClosure Required)) [ "Only" ] with
              | Error e -> failtestf "a wire-visible closure was refused: %s" (CodegenError.describe e)
              | Ok text ->
                  Expect.stringContains text "JStr \"<closure>\"" "the sentinel is what the model encodes"
                  Expect.stringContains text "member:(unit)" "and `unit` is what it carries"

          testCase "a HOST-ONLY member is absent from the model entirely"
          <| fun _ ->
              match
                  FStarTarget.vocabularyModule
                      "M"
                      (checkedOf (
                          tinyIdl
                              (TFn
                                  { FSharp = "int -> 'Msg"
                                    TypeScript = "never"
                                    Placeholder = "(fun _ -> ())" })
                              HostOnly
                      ))
                      [ "Only" ]
              with
              | Error e -> failtestf "a host-only member was refused: %s" (CodegenError.describe e)
              | Ok text ->
                  Expect.isFalse
                      (text.Contains "\"member\"")
                      "a member that is never on the wire has no place in a model OF the wire"

          testCase "the refusal is typed, and its case is the shared CodegenError channel"
          <| fun _ ->
              match FStarTarget.vocabularyModule "M" (checkedOf (tinyIdl TOp Required)) [ "Only" ] with
              | Ok _ -> failtest "expected a refusal"
              | Error(CodegenError.UnmodellableInFStar _) -> ()
              | Error other -> failtestf "expected UnmodellableInFStar, got %A" other

          // ---- every refusal class is reached, and by whom -------------------

          testCase
              "every refusal class of the backend is reached at least once — by the reference vocabulary or by a hand-written case"
          <| fun _ ->
              // Revision 173's acceptance says the reference vocabulary reaches every refusal
              // class "by construction (it was authored to reach every IdlType)". Checked
              // against the backend, that premise is FALSE, and the correction is worth
              // pinning: reaching every type case is not reaching every refusal class,
              // because most of the backend's refusals are about an ILL-FORMED IDL — an
              // undeclared record, a union arity mismatch, an unresolved type parameter — that
              // a well-formed certification vocabulary cannot carry, and the one refusal a
              // well-formed vocabulary CAN reach at kind level is the numeric default. The
              // reference vocabulary reaches that one (`Measure.value` declares
              // `Fixed { value = 0.0 }` and the model's numeric carriers are opaque). Its
              // `TKind` / `TOp` slots live in its OP vocabulary, which the model — a model of
              // nodes — does not walk, so those two classes are reached by the hand-written
              // cases above. Each row below names the class and what reaches it; a class the
              // backend gains without a row here is a refusal nothing exercises. Since Revision 877 no
              // entry is handed a vocabulary the declaration check refuses, so a class only an
              // ill-formed IDL reaches is the check's refusal, naming the fault: those rows name it.
              let reached = verdictOf

              let onlyTag = [ "Only" ]

              let withUnion (u: IdlUnion) (idl: Idl) = { idl with Unions = [ u ] }

              let classes: (string * string * (unit -> string option)) list =
                  [ "a numeric default the opaque model cannot spell",
                    "declared default the opaque numeric model cannot spell",
                    fun () ->
                        FStarTarget.partition (checkedOf ReferenceIdl.refIdl)
                        |> List.tryFind (fun v -> v.Tag = "Measure")
                        |> Option.bind _.Refusal
                    "a tree-op slot", "tree-op slot", (fun () -> refusalOf TOp)
                    "a bare-kind slot", "bare kind slot", (fun () -> refusalOf TKind)
                    "a host codec with no declared host type",
                    "host codec with no declared host type",
                    fun () ->
                        refusalOf (
                            THosted
                                { Refusal = Fuaran.Core.Idl.HostedRefusal.Sentence
                                  FSharp = ""
                                  Encode = "enc"
                                  Decode = "dec"
                                  Wire = None
                                  Format = None }
                        )
                    "a hosted slot declaring a string format (Revision 525)",
                    "which the model's string carries no predicate for",
                    (fun () -> refusalOf (hostedAt (Some TStr) (Some HostedFormat.Uuid)))
                    "an unresolved type parameter",
                    "declaration check refuses ($[\"kinds\"][0][\"fields\"][0][\"type\"]: kind 'Only', field 'member': type variable 'T' names a type parameter, and a kind declares none)",
                    fun () -> reached (tinyIdl (TVar "T") Required) onlyTag
                    "an undeclared record",
                    "declaration check refuses ($[\"kinds\"][0][\"fields\"][0][\"type\"]: kind 'Only', field 'member': names record 'Missing', which the vocabulary does not declare)",
                    (fun () -> reached (tinyIdl (TRecord("Missing", [])) Required) onlyTag)
                    "an undeclared union",
                    "declaration check refuses ($[\"kinds\"][0][\"fields\"][0][\"type\"]: kind 'Only', field 'member': names union 'Missing', which the vocabulary does not declare)",
                    fun () -> reached (tinyIdl (TUnion("Missing", [])) Required) onlyTag
                    // Revision 732 — refused before the model is built; since Revision 877 by the check.
                    "a union arity mismatch",
                    "applies union 'Slot' to 2 type argument(s); it declares 1",
                    fun () ->
                        tinyIdl (TUnion("Slot", [ TStr; TStr ])) Required
                        |> withUnion
                            { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                              Name = "Slot"
                              Params = [ "T" ]
                              Cases =
                                [ { Hosted = None
                                    Tag = "Fixed"
                                    Fields =
                                      [ { Name = "value"
                                          Type = TVar "T"
                                          Opt = Required
                                          Aliases = []
                                          Keyed = false
                                          Presence = None
                                          Annotations = Annotations.Empty } ]
                                    Annotations = Annotations.Empty } ]
                              Annotations = Annotations.Empty
                              Discrimination = UnionDiscrimination.Tagged }
                        |> fun idl -> reached idl onlyTag
                    "an undeclared kind", "undeclared kind", (fun () -> reached (tinyIdl TStr Required) [ "Absent" ])
                    "a default omitting a required member",
                    "declaration check refuses ($[\"kinds\"][0][\"fields\"][0][\"optionality\"][\"default\"]: kind 'Only', field 'member': the omit-at-default value does not fit the field's type (required field 'text' is absent))",
                    fun () ->
                        let idl =
                            tinyIdl (TUnion("Text", [])) (OmitDefault(VUnion("Inline", [])))
                            |> withUnion
                                { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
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
                                  Discrimination = UnionDiscrimination.Tagged }

                        reached idl onlyTag
                    "a transparent union case that is not a single scalar member",
                    "transparent union case that is not a single scalar member",
                    fun () ->
                        let idl =
                            tinyIdl (TUnion("Text", [])) Required
                            |> withUnion
                                { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                                  Name = "Text"
                                  Params = []
                                  Cases =
                                    [ { Hosted = None
                                        Tag = "Inline"
                                        Fields =
                                          [ { Name = "text"
                                              Type = TList TStr
                                              Opt = Required
                                              Aliases = []
                                              Keyed = false
                                              Presence = None
                                              Annotations = Annotations.Empty } ]
                                        Annotations = Annotations.Empty } ]
                                  Annotations = Annotations.Empty
                                  Discrimination = UnionDiscrimination.Tagged }

                        reached
                            { idl with
                                Harden =
                                    { idl.Harden with
                                        TransparentUnions = [ "Text", "Inline" ] } }
                            onlyTag ]

              let wrong =
                  [ for name, fragment, reach in classes do
                        match reach () with
                        | None ->
                            yield
                                sprintf "%s was NOT refused — the class is unreached, or the backend now admits it" name
                        | Some why when not (why.Contains fragment) ->
                            yield sprintf "the refusal of %s does not name the construct (%A): %s" name fragment why
                        | Some _ -> () ]

              Expect.equal wrong [] "every class is refused, naming the construct"

          // ---- Revision 525: the model is of the decoder the hosts implement --------

          testCase
              "Revision 525 — a hosted slot that DECLARES its wire is modelled at that wire, as every host decodes it"
          <| fun _ ->
              // The F# and TypeScript decoders check a declared wire form before the codec runs
              // (Revision 252), so a value that is not a string at a `Wire = Some TStr` slot is refused
              // by both. Until Revision 525 the model carried every hosted slot as a verbatim `jval`,
              // and the round trip was proved over a decoder that accepts what both hosts refuse.
              match
                  FStarTarget.vocabularyModule "M" (checkedOf (tinyIdl (hostedAt (Some TStr) None) Required)) [ "Only" ]
              with
              | Error e -> failtestf "a declared-wire hosted slot was refused: %s" (CodegenError.describe e)
              | Ok text ->
                  Expect.stringContains text "member:(string)" "the member is the declared wire's value"
                  Expect.isFalse (text.Contains "member:(jval num flt)") "not a verbatim value the hosts never accept"

              match
                  FStarTarget.vocabularyModule
                      "M"
                      (checkedOf (tinyIdl (hostedAt (Some(TList TStr)) None) Required))
                      [ "Only" ]
              with
              | Error e -> failtestf "a declared list wire was refused: %s" (CodegenError.describe e)
              | Ok text -> Expect.stringContains text "member:(list (string))" "a declared list wire is a list"

          testCase "Revision 525 — a hosted slot that declares NO wire stays a verbatim value"
          <| fun _ ->
              // D109.5's known disagreement, unchanged: a hosted slot with no declared wire is the
              // host codec's business, carried as the `jval` the wire holds.
              match FStarTarget.vocabularyModule "M" (checkedOf (tinyIdl (hostedAt None None) Required)) [ "Only" ] with
              | Error e -> failtestf "an undeclared-wire hosted slot was refused: %s" (CodegenError.describe e)
              | Ok text -> Expect.stringContains text "member:(jval num flt)" "the undeclared wire is a verbatim value"

          testCase "Revision 525 — a hosted FORMAT is refused by name: the model's string carries no format predicate"
          <| fun _ ->
              match refusalOf (hostedAt (Some TStr) (Some HostedFormat.Date)) with
              | None -> failtest "a formatted hosted slot was modelled rather than refused"
              | Some why ->
                  Expect.stringContains why "format 'date'" "the refusal names the format"
                  Expect.stringContains why "kind Only.member" "and where it was reached"

          // Revision 877 — the declaration check refuses the declaration itself, so neither the model nor
          // a host is handed it.
          testCase "Revision 525 — a declared wire NO host can read is refused by the declaration check"
          <| fun _ ->
              let unreadable = hostedAt (Some TJson) None

              Expect.equal
                  (refusalOf unreadable)
                  (Some(checkRefusal (tinyIdl unreadable Required)))
                  "the declaration check's refusal"

          testCase "Revision 525 — a default literal is admitted by the model exactly when the F# backend admits it"
          <| fun _ ->
              // One admissibility (`Decl.literal`), read by both backends. Each row is a declared
              // default the two used to decide separately; the F* target admitted the first three
              // and the F# backend refused them — the D33 agreement rule broken on the fourth
              // backend. The model's own boundary (an opaque number has no F* literal) is not an
              // admissibility question and is the one row where the two may differ.
              let level = Declare.enumWith "Level" [ "Low", "low"; "High", "high" ]

              let text =
                  { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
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
                          Annotations = Annotations.Empty }
                        { Hosted = None
                          Tag = "Empty"
                          Fields = []
                          Annotations = Annotations.Empty } ]
                    Annotations = Annotations.Empty
                    Discrimination = UnionDiscrimination.Tagged }

              let vocabulary (t: IdlType) (d: IdlValue) =
                  let idl = tinyIdl t (OmitDefault d)

                  { idl with
                      Enums = [ level ]
                      Unions = [ text ]
                      Harden =
                          { idl.Harden with
                              TransparentUnions = [ "Text", "Inline" ] } }

              // Revision 877 — a default the declaration check refuses is admitted by neither: neither is
              // handed it.
              let admitted (t: IdlType) (d: IdlValue) =
                  match Declare.check (vocabulary t d) with
                  | Error _ -> false, false
                  | Ok idl ->
                      (FStarTarget.vocabularyModule "M" idl [ "Only" ] |> Result.isOk),
                      (Gen.fsharpModule "M" idl [ "Only" ] |> Result.isOk)

              let rows: (string * IdlType * IdlValue * bool) list =
                  [ "an enum default by its HOST name (the wire spelling is `low`)", TEnum "Level", VEnum "Low", false
                    // Revision 539 — admitted by every backend since the empty-map default literal landed.
                    "an empty map", TMap TStr, VMap [], true
                    "an empty JSON object", TJson, VJson(JObj []), true
                    "a non-empty map", TMap TStr, VMap [ "k", VStr "v" ], false
                    "the union's declared TRANSPARENT case",
                    TUnion("Text", []),
                    VUnion("Inline", [ "text", VStr "x" ]),
                    false
                    "an enum default by its WIRE spelling", TEnum "Level", VEnum "low", true
                    "a tagged union case", TUnion("Text", []), VUnion("Empty", []), true
                    "a string", TStr, VStr "s", true
                    "an empty list", TList TStr, VList [], true ]

              for name, t, d, expected in rows do
                  let fstar, fsharp = admitted t d
                  Expect.equal fsharp expected (sprintf "%s: the F# backend's verdict" name)
                  Expect.equal fstar fsharp (sprintf "%s: the model admits it exactly when the F# backend does" name)

          // ---- the partition, per certification vocabulary -----------------

          testCase "every kind of every certification vocabulary is either modelled or refused BY NAME"
          <| fun _ ->
              for g in generated do
                  let verdicts = FStarTarget.partition (checkedOf g.Idl)

                  Expect.equal
                      (List.length verdicts)
                      (List.length g.Idl.Kinds)
                      (sprintf "%s: the partition is total over the vocabulary's kinds" g.Module)

                  for v in verdicts do
                      match v.Refusal with
                      | Some why ->
                          Expect.isTrue
                              (why.Length > 20)
                              (sprintf "%s: the refusal of '%s' says what could not be expressed" g.Module v.Tag)
                      | None -> ()

                  // The rule is a SUBSET of what the target can express, never a second opinion
                  // about expressibility — a kind it selects that the target then refuses would
                  // be a generator that contradicts its own partition.
                  let expressible = verdicts |> List.filter _.Refusal.IsNone

                  for tag in FStarTarget.proofKinds (checkedOf g.Idl) do
                      Expect.isTrue
                          (expressible |> List.exists (fun v -> v.Tag = tag))
                          (sprintf
                              "%s: the proof vocabulary selected '%s', which the target cannot express"
                              g.Module
                              tag)

          testCase
              "the certification set is a real slice of the backend: the two wire shapes, the whole of each sample, and one named boundary"
          <| fun _ ->
              // A partition that could express nothing would satisfy the clause above. What is
              // asserted here is what the set was CHOSEN for. The reference vocabulary carries
              // the type-model remainder and one BOUNDARY — `Measure`, refused for its numeric
              // default and nothing else — so a change that widened the refusal, or narrowed it
              // to nothing, reads as a change of coverage rather than as ordinary drift. The
              // two samples are on the declared non-default wire shape, and every kind of each
              // is modelled: a sample whose kinds started falling out of the proof vocabulary
              // would be a backend that had stopped covering the shape the reference one lacks.
              let refused (g: Generated) =
                  FStarTarget.partition (checkedOf g.Idl)
                  |> List.filter _.Refusal.IsSome
                  |> List.map _.Tag

              let byModule = generated |> List.map (fun g -> g.Module, g) |> Map.ofList

              Expect.equal
                  (refused byModule["Vocabulary"])
                  [ "Measure" ]
                  "the reference vocabulary's one boundary is the numeric-default kind, and only that"

              Expect.equal
                  (selection ReferenceIdl.refIdl |> List.length)
                  (List.length ReferenceIdl.refIdl.Kinds - 1)
                  "and every other reference kind is modelled"

              // The cost rule is NOT what selects here, and the difference is asserted so that a
              // reader who reaches for `proofKinds` meets the measurement rather than re-taking
              // it: over the reference vocabulary the rule keeps one kind of five.
              Expect.equal
                  (FStarTarget.proofKinds (checkedOf ReferenceIdl.refIdl))
                  [ "Group"; "Tally" ]
                  "`proofKinds`, the UI-scale cost control, would keep one reference kind — which is why the committed model does not use it"

              // The same boundary, and only that boundary, is what the third-domain sample
              // meets: `Note.voice` and `Chord.voice` declare the integer default `1`. Pinned as
              // a set rather than as "non-empty" so that a sample kind falling out for any OTHER
              // reason reads as the coverage change it is.
              for m, boundary in
                  [ "DocVocabulary", Set.empty
                    "ScoreVocabulary", Set.ofList [ "Chord"; "Note" ] ] do
                  let g = byModule[m]

                  Expect.equal
                      g.Idl.Wire.NodeEnvelope
                      NodeEnvelopeShape.FlatKind
                      (sprintf "%s is on the flat envelope" m)

                  Expect.equal
                      (refused g |> Set.ofList)
                      boundary
                      (sprintf "%s: the sample's only boundary is the numeric-default kind set" m)

                  Expect.equal
                      (selection g.Idl |> List.length)
                      (List.length g.Idl.Kinds - Set.count boundary)
                      (sprintf "%s: and every other kind of the sample is modelled" m)

              Expect.equal
                  ReferenceIdl.refIdl.Wire.NodeEnvelope
                  NodeEnvelopeShape.NestedKind
                  "the reference vocabulary is on the nested envelope, so the set reaches both"

          // ---- the declared shape (Revision 293) -------------------------------

          testCase
              "the header's declared shape and the emitted encoder AGREE for every certification vocabulary, and the encoder's key order is the interpreter's"
          <| fun _ ->
              // Before Revision 293 the committed `DocVocabulary.fst` announced "flat-kind envelope,
              // declaration key order" and emitted the nested, sorted form — a theorem about a
              // document nobody sends. The oracle here is the INTERPRETER (`Encode.encode`, the
              // one every host is certified against), never the model: for every modelled kind
              // whose encoder arm is a plain literal, the keys the arm writes are the keys the
              // interpreter writes for a sampled node of that kind, in the interpreter's order.
              for g in generated do
                  let model =
                      match
                          FStarTarget.vocabularyModuleFrom g.Provenance g.Module (checkedOf g.Idl) (selection g.Idl)
                      with
                      | Ok text -> lf text
                      | Error e -> failtestf "%s refused: %s" g.Module (CodegenError.describe e)

                  let flat = g.Idl.Wire.NodeEnvelope = NodeEnvelopeShape.FlatKind
                  let declared = g.Idl.Wire.KeyOrder = KeyOrder.Declared

                  let header =
                      sprintf
                          "VOCABULARY. Discriminator %s, %s envelope, %s key order."
                          ("\"" + g.Idl.Wire.Discriminator + "\"")
                          (if flat then "flat-kind" else "nested-kind")
                          (if declared then "declaration" else "ordinal-sorted")

                  Expect.stringContains model header (sprintf "%s's header states its declared shape" g.Module)

                  // The envelope: what the node TYPE and its encoder carry.
                  if flat then
                      Expect.isFalse
                          (model.Contains "and vkind (")
                          (sprintf "%s: a flat kind has no kind object, so no `vkind` type" g.Module)

                      Expect.isFalse (model.Contains "enc_vkind") (sprintf "%s: and no kind-object encoder" g.Module)

                      // A kind holding a presence-keyed union has one constructor per choice of case.
                      for tag in selection g.Idl do
                          Expect.isTrue
                              (Regex.IsMatch(model, sprintf @"(?m)^  \| C__node__%s(__\w+)? : id:string -> " tag))
                              (sprintf "%s: the node has a constructor per kind, `%s` carrying `id`" g.Module tag)
                  else
                      Expect.stringContains
                          model
                          "and vkind (num flt: eqtype) ="
                          (sprintf "%s: the nested kind is its own type" g.Module)

                      Expect.isTrue
                          (model.Contains "(\"kind\", enc_vkind k)")
                          (sprintf "%s: the node object carries the kind object under `kind`" g.Module)

                  // The key order, against the interpreter. A plain arm (no suffix chain, no
                  // conditional member) is one literal whose keys read in wire order; its keys
                  // must be exactly the interpreter's, and in the interpreter's order.
                  let plainArms =
                      [ for m in
                            Regex.Matches(
                                model,
                                @"(?m)^  \| (C__(node|vkind)__([A-Za-z0-9]+)) [^\n]*->\n    JObj \((.*)\)$"
                            ) -> m.Groups[2].Value, m.Groups[3].Value, m.Groups[4].Value ]
                      |> List.filter (fun (_, _, body) ->
                          not (body.Contains "sfx_" || body.Contains "match " || body.Contains "if "))

                  // Revision 723 (D291, D293) — a flat vocabulary whose node envelope declares a conditional
                  // member has none: that member is on every kind's object. That is the one reason a model
                  // may have none, and its key order is then held by the prover instead, by an encode fact
                  // over each of its node constructors (`canonicalFormModels`).
                  if List.isEmpty plainArms then
                      Expect.isTrue
                          (flat && g.Idl.NodeFields |> List.exists (fun f -> f.Presence.IsSome))
                          (sprintf
                              "%s has no plain encoder arm only because every kind's object holds a conditional envelope member"
                              g.Module)

                      match
                          CertificationVectors.canonicalFormModels ()
                          |> List.tryFind (fun v -> v.Model = g.Module)
                      with
                      | None -> failtestf "%s has no plain encoder arm and no encode facts" g.Module
                      | Some vm ->
                          let facts =
                              FStarTarget.vectorsModule "V" [ vm ]
                              |> Result.defaultWith (CodegenError.describe >> failtest)

                          for m in Regex.Matches(model, @"(?m)^  \| (C__node__\w+) :") do
                              let ctor = m.Groups[1].Value

                              Expect.isTrue
                                  (Regex.IsMatch(facts, Regex.Escape ctor + @"\b"))
                                  (sprintf "%s: an encode fact holds the node constructor %s" g.Module ctor)

                  for owner, tag, body in plainArms do
                      let modelKeys =
                          [ for m in Regex.Matches(body, @"\(""([^""]+)"", ") -> m.Groups[1].Value ]

                      // A nested node's one arm is `Node`; its sample is any modelled kind.
                      let sampleTag =
                          if owner = "node" && not flat then
                              List.head (selection g.Idl)
                          else
                              tag

                      let sampled =
                          match Sample.trySampleNodes g.Idl [ sampleTag ] 293 1 with
                          | Ok [ v ] -> v
                          | Error r -> failtestf "%s: the sampler refused %s: %s" g.Module tag r.Describe
                          | Ok other -> failtestf "%s: one sample of %s, got %d" g.Module tag (List.length other)

                      let wire =
                          match Encode.encode g.Idl sampled with
                          | Ok text -> text
                          | Error e -> failtestf "%s: the interpreter refused a sampled %s: %s" g.Module tag e

                      let wireKeys =
                          match Json.parse wire with
                          | Ok(JObj fs) -> fs |> List.map fst
                          | other ->
                              failtestf "%s: the interpreter wrote something other than an object: %A" g.Module other

                      // A nested kind's arm is the KIND object: compare it with the object under
                      // `kind`; the node arm is compared with the node object itself.
                      let oracleKeys =
                          if owner = "node" then
                              wireKeys
                          else
                              match Json.parse wire with
                              | Ok(JObj fs) ->
                                  match List.tryFind (fun (k, _) -> k = "kind") fs with
                                  | Some(_, JObj ks) -> ks |> List.map fst
                                  | _ -> failtestf "%s: no kind object under `kind`" g.Module
                              | _ -> []

                      // The sampler may omit an optional member the arm would have written had it
                      // been present; a plain arm has none, so the two lists are equal outright.
                      Expect.equal
                          modelKeys
                          oracleKeys
                          (sprintf
                              "%s: the model's `%s` encoder writes the interpreter's keys in the interpreter's order (%s)"
                              g.Module
                              tag
                              (if declared then "declaration order" else "ordinal-sorted"))

          testCase
              "a key the declared shape already places is a NAMED refusal on the member that collides with it, never a literal with two entries"
          <| fun _ ->
              // The model's objects are literals read back by `find_field`, which returns the
              // FIRST entry under a key — so a member whose key the shape already carries would
              // be a document the round trip cannot hold. The declaration check refuses every such
              // collision, and no entry of the target is handed a vocabulary it refuses (Revision 877).
              let onlyKind (fieldName: string) (shape: WireShape) (nodeFields: IdlField list) =
                  let t = tinyIdl TStr Required
                  let k = t.Kinds.Head

                  { t with
                      Kinds =
                          [ { k with
                                Fields = [ { k.Fields.Head with Name = fieldName } ] } ]
                      NodeFields = nodeFields
                      Wire = shape }

              let refusal (idl: Idl) = verdictOf idl [ "Only" ]

              let flat =
                  { WireShape.Default with
                      NodeEnvelope = NodeEnvelopeShape.FlatKind }

              let memberNamed (name: string) =
                  { Name = name
                    Type = TStr
                    Opt = Required
                    Aliases = []
                    Keyed = false
                    Presence = None
                    Annotations = Annotations.Empty }

              // A union case's object carries the discriminator beside its members in both shapes.
              let caseNamedDiscriminator =
                  { tinyIdl (TUnion("U", [])) Required with
                      Unions =
                          [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                              Name = "U"
                              Params = []
                              Cases =
                                [ { Hosted = None
                                    Tag = "C"
                                    Fields = [ memberNamed WireShape.Default.Discriminator ]
                                    Annotations = Annotations.Empty } ]
                              Annotations = Annotations.Empty
                              Discrimination = UnionDiscrimination.Tagged } ] }

              for idl, what in
                  [ onlyKind "id" flat [], "flat: a kind member named `id` collides with the node's id"
                    onlyKind flat.Discriminator flat [],
                    "flat: a kind member named the discriminator collides with the tag"
                    onlyKind "shared" flat [ memberNamed "shared" ],
                    "flat: a kind member sharing an envelope member's key collides in the one object"
                    onlyKind "member" WireShape.Default [ memberNamed "kind" ],
                    "nested: an envelope member named `kind` collides with the kind object's key"
                    onlyKind "member" WireShape.Default [ memberNamed "id" ],
                    "nested: an envelope member named `id` collides with the node's id"
                    onlyKind "member" flat [ memberNamed "id" ],
                    "flat: an envelope member named `id` collides with the node's id"
                    onlyKind "member" flat [ memberNamed flat.Discriminator ],
                    "flat: an envelope member named the discriminator collides with the tag"
                    onlyKind WireShape.Default.Discriminator WireShape.Default [],
                    "nested: a kind member named the discriminator collides with the tag in the kind object"
                    caseNamedDiscriminator, "a union case member named the discriminator collides with the case's tag" ] do
                  Expect.equal (refusal idl) (Some(checkRefusal idl)) what

              Expect.isNone
                  (refusal (onlyKind "id" WireShape.Default []))
                  "nested: a kind member named `id` is NOT a collision — the node's id and the kind object are different objects"

              Expect.isNone
                  (refusal (onlyKind "member" flat [ memberNamed "other" ]))
                  "and a flat vocabulary with distinct keys is modelled"

          // Revision 723 (DECISIONS.md D293) — a vocabulary the declaration check refuses has no document
          // that reads canonically, so a model of it would state a round trip nobody has checked (or not
          // type at all). Revision 877 — every entry takes a `CheckedIdl`, so none is handed one: the check
          // refuses each shape that was modelled, or threw, before.
          testCase "the target is never handed a vocabulary the declaration check refuses"
          <| fun _ ->
              let field (name: string) (t: IdlType) (opt: Optionality) : IdlField =
                  { Name = name
                    Type = t
                    Opt = opt
                    Aliases = []
                    Keyed = false
                    Presence = None
                    Annotations = Annotations.Empty }

              let vocab (fields: IdlField list) (wire: WireShape) : Idl =
                  { tinyIdl TStr Required with
                      Kinds =
                          [ { Tag = "K"
                              Category = "c"
                              Fields = fields
                              Annotations = Annotations.Empty } ]
                      Wire = wire }

              let flat =
                  { WireShape.Default with
                      NodeEnvelope = NodeEnvelopeShape.FlatKind }

              let cases =
                  [ "a condition on a Required member",
                    vocab
                        [ field "s" TStr Optional
                          { field "m" TStr Required with
                              Presence = Some(WhenPresent "s") } ]
                        WireShape.Default
                    "WhenPresent over a Required sibling",
                    vocab
                        [ field "s" TStr Required
                          { field "m" TStr Optional with
                              Presence = Some(WhenPresent "s") } ]
                        WireShape.Default
                    "WhenPresent over an OmitDefault sibling",
                    vocab
                        [ field "s" TStr (OmitDefault(VStr "z"))
                          { field "m" TStr Optional with
                              Presence = Some(WhenPresent "s") } ]
                        WireShape.Default
                    "WhenNonEmpty on an OmitDefault list",
                    vocab
                        [ { field "m" (TList TStr) (OmitDefault(VList [])) with
                              Presence = Some WhenNonEmpty } ]
                        WireShape.Default
                    "chained conditions",
                    vocab
                        [ { field "a" TStr Optional with
                              Presence = Some(WhenPresent "b") }
                          { field "b" TStr Optional with
                              Presence = Some(WhenPresent "c") }
                          field "c" TStr Optional ]
                        WireShape.Default
                    "a flat-envelope kind member aliased as the node id",
                    vocab
                        [ { field "count" TStr Optional with
                              Aliases = [ "id" ] } ]
                        flat
                    "an alias spelt as a sibling's canonical name",
                    vocab
                        [ { field "a" TStr Optional with
                              Aliases = [ "b" ] }
                          field "b" TStr Optional ]
                        WireShape.Default ]

              for what, idl in cases do
                  Expect.isError (Declare.check idl) (what + ": the check refuses it")

              // Behind the check, the model's own statement of a condition's absence answers a refusal
              // for a member that has none, never an exception.
              match Emit.FStarModel.absentValue "kind K.m" "m" None with
              | Error e ->
                  Expect.equal
                      (CodegenError.describe e)
                      "the F* proof model cannot express the presence condition of member 'm', which is neither optional nor omitted at a default, so it has no absence (at kind K.m)"
                      "a required member's absence is refused by name"
              | Ok v -> failtestf "a required member was given the absence %s" v

              Expect.equal
                  (Emit.FStarModel.absentValue "w" "m" (Some None))
                  (Ok "None")
                  "an optional member is absent as None"

              Expect.equal
                  (Emit.FStarModel.absentValue "w" "m" (Some(Some "d")))
                  (Ok "d")
                  "one omitted at a default is at it"

          // Revision 878 (DECISIONS.md D303.2) — see [[drawCondition]]. Each draw is counted by shape before the
          // check (drawn), behind it (admitted), and by what the model answers (modelled, or refused).
          testCase "a presence condition the check admits reads a sibling every constructor holds as its own"
          <| fun _ ->
              let draws = 840
              let index (s: ConditionShape) = List.findIndex ((=) s) conditionShapes

              let drawn, admitted, modelled =
                  Array.zeroCreate 14, Array.zeroCreate 14, Array.zeroCreate 14

              let modelledBy = Array.zeroCreate 3
              let mutable rng = ConfRng.ofSeed 878

              for _ in 1..draws do
                  let (shape, owner, idl), next = drawCondition rng
                  rng <- next
                  drawn[index shape] <- drawn[index shape] + 1

                  match Declare.check idl with
                  | Error _ -> ()
                  | Ok vocabulary ->
                      admitted[index shape] <- admitted[index shape] + 1

                      match Emit.FStarModel.model vocabulary.Idl [ "K" ] with
                      | Error e ->
                          let said = CodegenError.describe e
                          Expect.isFalse (said.Contains "presence condition") (sprintf "%A: %s" shape said)
                      | Ok model ->
                          modelled[index shape] <- modelled[index shape] + 1
                          modelledBy[owner] <- modelledBy[owner] + 1

                          let constructors =
                              model.Kinds
                              @ (model.Records |> Map.toList |> List.collect snd)
                              @ (model.Cases |> Map.toList |> List.collect snd)

                          let conditioned =
                              [ for label, ms in constructors do
                                    for m in ms do
                                        match Emit.FStarModel.conditionSibling m with
                                        | Some s -> label, ms, s
                                        | None -> () ]

                          Expect.isNonEmpty conditioned (sprintf "%A: the drawn condition is modelled" shape)

                          for label, ms, s in conditioned do
                              Expect.isTrue
                                  (ms |> List.exists (fun o -> o.Name = s && o.Held.IsNone))
                                  (sprintf "%A: constructor %s holds '%s' as a member of its own" shape label s)

              for s in conditionShapes do
                  let i = index s
                  Expect.isGreaterThanOrEqual drawn[i] 30 (sprintf "%A is drawn" s)

                  if admissibleShapes.Contains s then
                      Expect.isGreaterThan modelled[i] 0 (sprintf "%A is admitted and modelled" s)
                  else
                      Expect.equal admitted[i] 0 (sprintf "the check refuses every condition %A" s)

              for owner in 0..2 do
                  Expect.isGreaterThan modelledBy[owner] 0 (sprintf "a holder of kind %d is modelled" owner)

          // ---- the certified bound (Revision 879, DECISIONS.md D303.3) -----------

          // The bound the model refuses past is one value in the package, and the vocabularies the leg
          // checks are the suite's: read from their declarations, they are the bound, or one moved alone.
          testCase "the certified bound is what the certification set declares: cases, synthesisers and holders"
          <| fun _ ->
              let bound = Emit.FStarModel.certifiedBound

              let keyedOf (idl: Idl) =
                  [ for u in idl.Unions do
                        match u.Discrimination with
                        | UnionDiscrimination.ByPresence rules -> u, rules
                        | UnionDiscrimination.Tagged -> () ]

              let unions = generated |> List.collect (fun g -> keyedOf g.Idl)

              let holders =
                  [ for g in generated do
                        let holds (fs: IdlField list) =
                            fs
                            |> List.exists (fun f ->
                                match f.Type with
                                | TUnion(n, _) -> keyedOf g.Idl |> List.exists (fun (u, _) -> u.Name = n)
                                | _ -> false)

                        for k in g.Idl.Kinds do
                            if holds k.Fields then
                                Emit.FStarModel.KeyedHolder.Kind

                        for r in g.Idl.Records do
                            if holds r.Fields then
                                if r.Params.IsEmpty then
                                    Emit.FStarModel.KeyedHolder.Record
                                else
                                    Emit.FStarModel.KeyedHolder.ParameterisedRecord

                        for u in g.Idl.Unions do
                            for c in u.Cases do
                                if holds c.Fields then
                                    if u.Params.IsEmpty then
                                        Emit.FStarModel.KeyedHolder.Case
                                    else
                                        Emit.FStarModel.KeyedHolder.ParameterisedCase

                        for o in g.Idl.Ops do
                            Expect.isFalse (holds o.Fields) (sprintf "%s: op '%s' holds none" g.Module o.Tag) ]

              Expect.isTrue
                  (generated |> List.exists (fun g -> g.Module = "LayoutHoldersVocabulary"))
                  "the holders vocabulary is in the certification set"

              Expect.equal
                  (unions |> List.map (fun (u, _) -> u.Cases.Length) |> List.max)
                  bound.Cases
                  "the largest case count"

              Expect.equal
                  (unions
                   |> List.collect (fun (_, rules) ->
                       [ for r in rules ->
                             rules
                             |> List.filter (fun o -> o.Synthesised |> List.exists (fun (m, _) -> m = r.Key))
                             |> List.length ])
                   |> List.max)
                  bound.Synthesisers
                  "the most cases that synthesise one key"

              Expect.equal (set holders) (set bound.Holders) "the holders named"

          testCase "a form past the certified bound is refused by name: the form, the bound and the kind"
          <| fun _ ->
              let bound = Emit.FStarModel.certifiedBound

              let onKind u =
                  fst (heldBy Emit.FStarModel.KeyedHolder.Kind u)

              let synthesising = synthesisedBy (bound.Synthesisers + 1)

              Expect.isLessThanOrEqual
                  synthesising.Cases.Length
                  bound.Cases
                  "the synthesiser form is inside the case bound, so it is refused for its key"

              let past =
                  [ onKind (ofCases (bound.Cases + 1)),
                    "kind H.k",
                    sprintf "'U' of %d cases, past the certified bound (%d cases)" (bound.Cases + 1) bound.Cases
                    onKind synthesising,
                    "kind H.k",
                    sprintf
                        "'U', whose key 'k1' %d cases synthesise, past the certified bound (a key %d cases synthesise)"
                        (bound.Synthesisers + 1)
                        bound.Synthesisers
                    for h in everyHolder do
                        if not (List.contains h bound.Holders) then
                            let idl, site = heldBy h (ofCases 2)

                            idl,
                            site,
                            sprintf "'U' held by %s, past the certified bound (held by " (Emit.FStarModel.holderName h) ]

              Expect.equal
                  past.Length
                  3
                  "one form per dimension: the cases, the synthesisers and the one holder not named"

              for idl, site, form in past do
                  match verdictOnH idl with
                  | None -> failtestf "the target models a form past the certified bound: %s" form
                  | Some why ->
                      Expect.stringContains why ("the presence-keyed union " + form) "the form and the bound"
                      Expect.stringContains why "moving the bound is a certification run" "and what moves it"
                      Expect.stringEnds why (sprintf "(at %s)" site) "at the field that holds it"

          // The certified vocabularies' own forms are held byte for byte by the generation diff below;
          // these are the same forms at the bound, each alone.
          testCase "a form at the certified bound is modelled, under every holder the bound names"
          <| fun _ ->
              let bound = Emit.FStarModel.certifiedBound

              let onKind u =
                  fst (heldBy Emit.FStarModel.KeyedHolder.Kind u)

              let at =
                  [ sprintf "a union of %d cases" bound.Cases, onKind (ofCases bound.Cases)
                    sprintf "a key %d cases synthesise" bound.Synthesisers, onKind (synthesisedBy bound.Synthesisers)
                    for h in bound.Holders do
                        "a union held by " + Emit.FStarModel.holderName h, fst (heldBy h (ofCases 2)) ]

              for form, idl in at do
                  Expect.equal (verdictOnH idl) None (sprintf "%s is modelled" form)

          // D286.8 named a presence-keyed union on an op among the forms emitted unchecked. The target
          // models a kind selection's wire: an op is no kind, and its slot (`TOp`) is refused by name.
          testCase "a presence-keyed union on an op reaches no model, past the certified bound or not"
          <| fun _ ->
              let bound = Emit.FStarModel.certifiedBound
              let onKind, _ = heldBy Emit.FStarModel.KeyedHolder.Kind (ofCases 2)

              let onOp =
                  { onKind with
                      Kinds = onKind.Kinds |> List.filter (fun k -> k.Tag = "N")
                      Unions = [ ofCases (bound.Cases + 1) ]
                      Ops =
                          [ { Tag = "O"
                              Category = "op"
                              Fields = [ plainField "k" (TUnion("U", [])) Required ]
                              Annotations = Annotations.Empty } ] }

              let modelOf (idl: Idl) (tags: string list) =
                  FStarTarget.vocabularyModuleFrom Provenance.supplied "M" (checkedOf idl) tags

              let pick = Emit.FStarModel.pickFunction "U"

              match modelOf onKind [ "N"; "H" ], modelOf onOp [ "N" ] with
              | Ok held, Ok opModel ->
                  Expect.stringContains held pick "a kind holding the union reads it"
                  Expect.isFalse (opModel.Contains pick) "the op's union is in no model"
              | _ -> failtest "expected a model of each vocabulary"

              Expect.equal
                  (FStarTarget.partition (checkedOf onOp) |> List.map _.Tag)
                  [ "N" ]
                  "the partition is of kinds"

              match modelOf onOp [ "O" ] with
              | Error e -> Expect.stringContains (CodegenError.describe e) "an undeclared kind 'O'" "an op is no kind"
              | Ok _ -> failtest "the target modelled an op as a kind"

          // ---- the generation diff ------------------------------------------

          testCase
              "every committed proofs/<M>.fst and <M>Proofs.fst IS a fresh generation from its certification vocabulary"
          <| fun _ ->
              for g in generated do
                  let remedy =
                      sprintf
                          "VOCABULARY DRIFT — %s has moved and the committed F* files have not.\n"
                          (match g.Module with
                           | "Vocabulary" -> "the reference vocabulary"
                           | m -> "the vendored sample behind " + m)
                      + "Regenerate them with `dotnet run --project tools/Fuaran.Core.Tools -- render fstar`,\n"
                      + "commit them, and re-run the proof leg: the model must still check, and the round trip\n"
                      + "must still discharge, over the new vocabulary."

                  for path, result in pair g do
                      let name = Path.GetFileName path

                      match result with
                      | Error e ->
                          failtestf "%s: the F* target refused the vocabulary: %s" name (CodegenError.describe e)
                      | Ok text ->
                          Expect.isTrue (File.Exists path) (sprintf "proofs/%s is committed" name)

                          Expect.equal
                              (lf text)
                              (lf (File.ReadAllText path))
                              (sprintf "proofs/%s has drifted from a fresh generation.\n%s" name remedy)

          testCase "no committed model was generated from anything but this repository — the header names its source"
          <| fun _ ->
              // The generation diff above already implies this; it is stated on its own because
              // it is the sentence Revision 173 exists for. A model whose header named the shared
              // corpus would be a domain's proof back in the substrate's leg.
              for g in generated do
                  for path in [ modelPath g; proofsPath g ] do
                      let name = Path.GetFileName path
                      let text = File.ReadAllText path

                      Expect.stringContains
                          text
                          "tests/Fuaran.Core.Idl.Tests/Fixtures/"
                          (sprintf "proofs/%s names a source inside this repository (the fixtures library)" name)

                      Expect.isFalse
                          (text.Contains "pinned wire-format IDL" || text.Contains "idl.json")
                          (sprintf "proofs/%s does not name the shared corpus as its source" name)

          // ---- the theorems emitter -------------------------------------------

          testCase "the theorems emitter produces a proof script over the same walk"
          <| fun _ ->
              // The committed `<M>Proofs.fst` are held above; this pins the property the pair
              // needs at a vocabulary nothing else owns: the two emitters agree about WHICH
              // vocabulary they are talking about. (Revision 150 measured the emitted round trip
              // NOT discharging at the UI vocabulary's twenty kinds, for a structural reason
              // the `vocabulary-round-trip` row records; at the certification set it discharges,
              // which is why the scripts are committed since Revision 173. The per-constructor lemma
              // shape that reaches UI scale is Revision 168's, pinned below.)
              match
                  FStarTarget.vocabularyModule "M" (checkedOf (tinyIdl TStr Required)) [ "Only" ],
                  FStarTarget.proofsModule "MP" "M" (checkedOf (tinyIdl TStr Required)) [ "Only" ]
              with
              | Error e, _
              | _, Error e -> failtestf "the target refused a one-scalar vocabulary: %s" (CodegenError.describe e)
              | Ok model, Ok proofs ->
                  Expect.stringContains model "let rec dec_node" "the model declares the node decoder"
                  Expect.stringContains proofs "open M" "the proof script opens the model it is about"

                  Expect.stringContains
                      proofs
                      "dec_node (enc_node #num #flt x) == Ok x"
                      "and states the round trip over the generated definitions"

          testCase "the un-suffixed entry points emit the generator's own provenance, and a named one replaces it"
          <| fun _ ->
              // `vocabularyModule` / `proofsModule` are the shipped entry points a caller with no
              // named source uses; `…From` is what a caller with one passes. The default must not
              // claim a source it does not have — until Revision 173 it named this repository's
              // corpus and its check script in a package a domain generates from.
              let idl = tinyIdl TStr Required

              match
                  FStarTarget.vocabularyModule "M" (checkedOf idl) [ "Only" ],
                  FStarTarget.vocabularyModuleFrom generated.Head.Provenance "M" (checkedOf idl) [ "Only" ]
              with
              | Error e, _
              | _, Error e -> failtestf "the target refused a one-scalar vocabulary: %s" (CodegenError.describe e)
              | Ok plain, Ok named ->
                  Expect.stringContains plain "the IDL its caller supplied" "the default names no source it cannot know"
                  Expect.isFalse (plain.Contains "proofs/check.ps1") "and no script of this repository"
                  Expect.stringContains named "ReferenceIdl.fs" "a named provenance is what the header carries"
                  Expect.stringContains named "F* BACKEND" "and what the model is a property of"

          // ---- the lemma SHAPE — one per constructor, the presence split LINEAR (Revision 182) ----
          //
          // These pin the emitted TEXT, not a prover result: the certification set's scripts are
          // checked by `proofs/check.ps1`, and the UI-scale fixture below is never checked here
          // at all. What is pinned is that the emitter isolates every constructor's object
          // shapes in its own query — the structural fix Revision 150 named for the failure it
          // measured at twenty UI kinds — so that an adopter at that scale (`ref-1754`)
          // inherits a generator already proved to emit the shape, and so that the certification
          // set itself exercises the split rather than leaving it to be met first elsewhere.

          testCase "the reference vocabulary's round trip is one lemma per kind, and `rt_vkind` is only the case split"
          <| fun _ ->
              let proofs = proofsOver ReferenceIdl.refIdl
              let kinds = selection ReferenceIdl.refIdl |> Set.ofList

              Expect.equal
                  (armLemmas "rt_vkind" proofs |> Set.ofList)
                  kinds
                  "one `rt_vkind__<Kind>` per modelled kind — the per-kind lemma the phase was cut for — and none for a refused kind"

              Expect.equal
                  (bodyOf "rt_vkind" proofs)
                  [ for k in selection ReferenceIdl.refIdl -> sprintf "rt_vkind__%s #num #flt x" k ]
                  "`rt_vkind`'s arms cite the per-kind lemmas and prove nothing themselves, so no query carries two kinds' shapes"

              Expect.isTrue
                  (proofs.Contains "\nlet rec rt_node (#num #flt: eqtype)")
                  "`rt_node` stays the family's first `let rec` — the top-level declaration the claims ladder resolves"

          testCase
              "a constructor with `presenceSplitAt` or more conditional members is proved one LOOKUP per member — and the certification set reaches the split"
          <| fun _ ->
              let proofs = proofsOver ReferenceIdl.refIdl

              Expect.isEmpty
                  (patternLemmas proofs)
                  "Revision 168's `__p<bits>` per-pattern lemmas are gone — the split is by member now, not by pattern"

              // The literal figure, so that a move in the reference vocabulary reads as the
              // coverage change it is: the node envelope (hidden, label) and `Embed`
              // (contentHash, props) each carry exactly two conditional members, and `Embed`
              // carries one always-emitted member (`moduleId`) that sorts after `contentHash`.
              // Revision 293: the vocabulary is `Sorted`, so the node's fixed keys `id` and `kind`
              // sort AFTER `hidden` and are two more always-emitted entries the decoder reads
              // past that member's test — two lookups the model of a document nobody sends did
              // not need.
              Expect.equal
                  (lookupLemmas proofs |> List.length)
                  21
                  "the reference vocabulary reaches the split three times: the envelope's two conditional members (four lookups) plus `id` and `kind` sorted after `hidden` (two), `Embed`'s two plus the always-emitted `moduleId` (five), and (Revision 639) `Tally`'s two (`at`, `digest`) plus the six always-emitted members sorted after `at` (ten)"

              Expect.equal
                  (lookupLemmas proofs |> List.length)
                  (expectedLookupCount [ "id"; "kind" ] ReferenceIdl.refIdl.NodeFields
                   + ([ for k in ReferenceIdl.refIdl.Kinds do
                            if List.contains k.Tag (selection ReferenceIdl.refIdl) then
                                expectedLookupCount [ ReferenceIdl.refIdl.Wire.Discriminator ] k.Fields ]
                      |> List.sum))
                  "and the figure is `2k + r'` per split constructor, computed the same way the emitter does"

              for name in lookupLemmas proofs do
                  if name.EndsWith "__present" || name.EndsWith "__absent" then
                      Expect.equal
                          (conditionalsPinned name proofs)
                          1
                          (sprintf
                              "%s pins exactly ONE conditional member — the others stay free, which is what makes the count linear"
                              name)

              Expect.stringContains
                  proofs
                  "lk_vkind__Embed__content_hash__present #num #flt x"
                  "the constructor's own lemma cites each member's lookup"

              for name in lookupLemmas proofs do
                  Expect.isGreaterThan
                      (lookupFuelOf name proofs)
                      2
                      (sprintf
                          "%s carries its own scoped fuel — `find_field` pushes through a key it is not looking for, and the default two unfoldings do not reach past the second"
                          name)

          testCase
              "at UI scale — a five-optional envelope and an eleven-member kind with five conditional — the split isolates every shape (shape only; no prover run)"
          <| fun _ ->
              // The scale Revision 150 measured the ONE-LEMMA shape failing at: the UI vocabulary's
              // node envelope carried five optional members (a 65-goal `rt_node` query that
              // failed a `--quake` seed) and its widest kind eleven members, five of them
              // conditional (an arm that failed outright). Authored here with neutral names
              // rather than read from the UI vocabulary's `idl.json`: this repository has no
              // reader for that artefact (`Artifact` renders one and parses none), Revision 123
              // removed the UI fixture from this project when Revision 114 cut the reference
              // vocabulary, and the property the adopter inherits is the SCALE, not the names.
              let proofs = proofsOver uiScaleIdl

              Expect.isEmpty
                  (patternLemmas proofs)
                  "not one `__p<bits>` lemma is emitted at any width — the 2^k shape is gone, not merely smaller"

              let under (prefix: string) =
                  lookupLemmas proofs |> List.filter (fun n -> n.StartsWith prefix) |> List.length

              Expect.equal
                  (under "lk_node__Node__")
                  (expectedLookupCount [ "id"; "kind" ] uiScaleIdl.NodeFields)
                  "the envelope's five conditional members, two lookups each, and the node's fixed keys that sort after the first of them (Revision 293)"

              Expect.equal
                  (under "lk_vkind__Wide__")
                  (expectedLookupCount
                      [ uiScaleIdl.Wire.Discriminator ]
                      (uiScaleIdl.Kinds |> List.find (fun k -> k.Tag = "Wide")).Fields)
                  "the wide kind's five conditional members and the always-emitted members that sort after the first of them"

              // THE FIGURE THE PHASE WAS CUT FOR. Revision 168's shape emitted 2^16 = 65,536 lemmas
              // for this one kind (`ref-1754` measured 71,722 across the vocabulary, in a
              // 114 MB script). The linear shape emits 2*16 + 1: two per conditional member, plus
              // the one always-emitted member that sorts after them, and ONE round-trip lemma.
              Expect.equal
                  (under "lk_vkind__Grid__")
                  33
                  "a kind with sixteen conditional members emits 2*16 + 1 lookups, where the per-pattern split emitted 65,536"

              Expect.equal
                  (armLemmas "rt_vkind" proofs |> List.filter (fun n -> n = "Grid") |> List.length)
                  1
                  "and exactly one round-trip lemma for that kind"

              for name in lookupLemmas proofs do
                  if name.EndsWith "__present" || name.EndsWith "__absent" then
                      Expect.equal
                          (conditionalsPinned name proofs)
                          1
                          (sprintf "%s pins exactly the one conditional member it is about" name)

              Expect.equal
                  (bodyOf "rt_vkind" proofs)
                  [ "rt_vkind__Leaf #num #flt x"
                    "rt_vkind__Branch #num #flt x"
                    "rt_vkind__Wide #num #flt x"
                    "rt_vkind__Grid #num #flt x" ]
                  "the kind case split cites each kind's lemma, in declaration order"

              Expect.equal
                  (bodyOf "rt_vkind__Leaf" proofs |> List.length)
                  1
                  "a kind under the threshold is proved in one query, as before"

          testCase
              "the MODEL binds one suffix per conditional member and writes no tail twice — linear in k, where Revision 182's emitter was 2^k"
          <| fun _ ->
              // Revision 204. Revision 182's emitter wrote the member list's tail into BOTH arms of every
              // conditional member's test, so this kind's encoder was 2^16 tails long (5,318,686
              // characters on its probe; the pinned prover died loading it). Each assertion below
              // fails against that emitter — which is the go-red — and holds against this one.
              let model = modelOver uiScaleIdl
              let grid = encoderArm "Grid" model

              Expect.equal
                  (Regex.Matches(grid, @"\blet s[0-9]+ = sfx_vkind__Grid__c[0-9]+ ").Count)
                  16
                  "one `let` per conditional member, each binding that member's suffix"

              Expect.equal
                  (Regex.Matches(grid, "\"rows\"").Count)
                  1
                  "the always-emitted member after them is written ONCE — no tail is duplicated into both arms of a test"

              Expect.equal
                  (Regex.Matches(model, @"(?m)^let sfx_vkind__Grid__c[0-9]+ \(#num #flt: eqtype\)").Count)
                  16
                  "and each suffix is a top-level definition — a term a lemma can be stated about"

              Expect.equal
                  (Regex.Matches(model, @"(?m)^\[@@""opaque_to_smt""\]\r?\nlet sfx_").Count)
                  (Regex.Matches(model, @"(?m)^let sfx_").Count)
                  "every suffix is opaque to the solver, so no query sees through one except its own three lemmas"

              // Linear, measured on the emitted text: doubling k at most doubles the arm (plus the
              // one-character growth of the local names past s9), where 2^k squares it.
              let arm k =
                  (encoderArm "Grid" (modelOver (gridAt k))).Length

              Expect.isLessThan
                  (float (arm 16))
                  (2.2 * float (arm 8))
                  (sprintf
                      "the Grid arm grows linearly in k (k=4: %d, k=8: %d, k=16: %d characters)"
                      (arm 4)
                      (arm 8)
                      (arm 16))

              let proofs = proofsOver uiScaleIdl

              Expect.stringContains
                  proofs
                  "sk_vkind__Grid__c00__none #num #flt"
                  "the negative lookup is a chain over the named suffixes, citing the absent member's own `none` step"

              for step in [ "skip"; "hit"; "none" ] do
                  Expect.equal
                      (Regex.Matches(proofs, sprintf @"(?m)^let sk_vkind__Grid__c[0-9]+__%s " step).Count)
                      16
                      (sprintf "one `%s` step per suffix, proved by revealing it" step)

          testCase
              "every link of a suffix chain APPLIES a per-slot option encoder — no `match` or `if` sits in a chain argument for a lookup's VC to split on"
          <| fun _ ->
              // Revision 222. Revision 204's links carried the member's option encoding INLINE — a
              // `match` for an optional member, an `if` for an omit-at-default one — and a lookup
              // lemma re-binds the chain in its BODY, where each of those is a computation F*
              // splits the verification condition on: 58.6 units of rlimit for the first k=16
              // lookup. Each assertion below fails against that emitter (the go-red: 0 applications
              // where 16 are expected) and holds against this one, whose k=16 lookups discharge at
              // under half a unit.
              let model = modelOver uiScaleIdl
              let grid = encoderArm "Grid" model

              Expect.equal
                  (Regex.Matches(grid, @"= sfx_vkind__Grid__c[0-9]+ #num #flt \(enc_opt_str #num #flt f[0-9]+\) ").Count)
                  16
                  "each of the sixteen links applies `enc_opt_str` to its member"

              Expect.isFalse
                  (Regex.IsMatch(grid, @"#num #flt \((match|if) "))
                  "and no link's argument is a `match` or an `if`"

              let wide = encoderArm "Wide" model

              Expect.isTrue
                  (Regex.IsMatch(wide, @"sfx_vkind__Wide__j #num #flt \(enc_dflt_str #num #flt \(""x""\) f[0-9]+\)"))
                  (sprintf
                      "an omit-at-default member applies `enc_dflt_<slot>` with its default as an ARGUMENT: %s"
                      wide)

              for helper in [ "enc_opt_str"; "enc_opt_bool"; "enc_dflt_str"; "enc_dflt_bool" ] do
                  Expect.equal
                      (Regex.Matches(model, sprintf @"(?m)^and %s \(#num #flt: eqtype\)" helper).Count)
                      1
                      (sprintf "`%s` is emitted once, as a member of the encoder family" helper)

              Expect.stringContains
                  (proofsOver uiScaleIdl)
                  "sk_vkind__Grid__c00__hit #num #flt (enc_opt_str #num #flt f0)"
                  "and the lookups cite their steps at the same application, so the body re-binds no `match`"

          testCase
              "a defaulted list, record or union member's wrapper RECEIVES its encoding — the family recursion stays on the member, which is what lets F* see it terminate"
          <| fun _ ->
              // Revision 256. Revision 222's omit-at-default wrapper took the member and encoded it
              // itself — `if v = d then None else Some (JArr (enc_items_l_node v))` under
              // `(decreases v)` — which, for a slot whose encoder is in the mutual family, is a
              // recursive call on the SAME value the wrapper decreases on. The pinned prover
              // refuses it (`Error 19 ... Failed to prove: v << v`), so every vocabulary with such
              // a member in a suffixed constructor emitted a model that does not check; the first
              // was `ref-1860`'s. The encoding is now built at the CALL SITE, on the member
              // itself — a strict subterm of the value the calling encoder decreases on — and the
              // wrapper only chooses between it and absence. Each assertion below fails against
              // the 0.31.0 emitter (the go-red: the wrapper takes two value arguments and encodes
              // `v`) and holds against this one, whose model and proof script check under
              // `--report_assumes error` (STABILITY.md, 0.32.0). Revision 525 took the MAP row out: an
              // empty-map default is refused by every backend now (`Decl.literal`, the admissibility
              // the F# backend always applied), so no model carries a map omit-default wrapper.
              let model = modelOver defaultedFamilyIdl
              let holder = encoderArm "Holder" model

              for helper, fieldName, encoded, dflt in
                  [ "enc_dflt_l_node", "items", "JArr (enc_items_l_node %s)", "[]"
                    "enc_dflt_r_pt", "at", "enc_r_pt %s", "(C__r_pt__Mk (\"o\"))"
                    "enc_dflt_u_src", "src", "enc_u_src %s", "(C__u_src__Lit (\"\"))" ] do
                  let call =
                      Regex.Match(
                          holder,
                          sprintf
                              @"sfx_vkind__Holder__%s #num #flt \(%s #num #flt \(%s\) (f[0-9]+) \((.*?)\)\) "
                              fieldName
                              helper
                              (Regex.Escape dflt)
                      )

                  Expect.isTrue
                      call.Success
                      (sprintf
                          "`%s` is applied to its default, the member and the member's ENCODING: %s"
                          fieldName
                          holder)

                  Expect.equal
                      call.Groups[2].Value
                      (encoded.Replace("%s", call.Groups[1].Value))
                      (sprintf "`%s`'s encoding is built at the call site, on the member binder itself" fieldName)

                  let head =
                      Regex.Match(model, sprintf @"(?m)^and %s \(#num #flt: eqtype\) (.*) =\n(.*)$" helper)

                  Expect.isTrue head.Success (sprintf "`%s` is emitted as a member of the encoder family" helper)

                  Expect.stringContains
                      head.Groups[1].Value
                      "(e: jval num flt)"
                      (sprintf "`%s` takes the encoding as an argument" helper)

                  Expect.equal
                      head.Groups[2].Value
                      "  if v = d then None else Some e"
                      (sprintf "`%s` calls nothing: it only chooses between the encoding and absence" helper)

              // The leaf control: a scalar default's wrapper was never at fault — its encoding
              // calls nothing in the family — and keeps the Revision 222 shape byte for byte, which is
              // why every committed certification model regenerates unchanged (the generation diff
              // above is that assertion).
              Expect.isTrue
                  (Regex.IsMatch(
                      holder,
                      @"sfx_vkind__Holder__flag #num #flt \(enc_dflt_bool #num #flt \(false\) f[0-9]+\) "
                  ))
                  (sprintf "a leaf default keeps the two-argument application: %s" holder)

              Expect.stringContains
                  model
                  "and enc_dflt_bool (#num #flt: eqtype) (d: bool) (v: bool) : Tot (option (jval num flt)) (decreases v) =\n  if v = d then None else Some (JBool v)\n"
                  "and its wrapper still encodes the value itself"

              // Until Revision 732 the certification set reached NONE of the four family-slot wrappers,
              // which is why Core's own proof leg stayed green over a defect every such consumer met.
              // The two parameterised-record vocabularies reach the LIST wrapper (`Tagged<T>.items`,
              // omitted at the empty list, at a string and at a union), so the committed models carry
              // the Revision 256 shape under the prover. Since Revision 723 the canonical-form law set's
              // vocabulary reaches the list wrapper (`Select.options`) and the MAP wrapper
              // (`Notify.args`), both omitted at their empty defaults. No certification vocabulary
              // reaches the record or union wrapper in a suffixed constructor: those two are held by
              // the assertions above alone.
              for g in generated do
                  match FStarTarget.vocabularyModule g.Module (checkedOf g.Idl) (selection g.Idl) with
                  | Error e -> failtestf "%s: the target refused it: %s" g.Module (CodegenError.describe e)
                  | Ok text ->
                      let wrappers =
                          [ for m in
                                Regex.Matches(
                                    lf text,
                                    @"(?m)^and (enc_dflt_(?:l|m|r|u)_[a-z0-9_]+) \(#num #flt: eqtype\) (.*) =\n(.*)$"
                                ) -> m.Groups[1].Value, m.Groups[2].Value, m.Groups[3].Value ]

                      let reached =
                          if g.Module.StartsWith("Parameterised", System.StringComparison.Ordinal) then
                              Some [ "enc_dflt_l_str"; "enc_dflt_l_u_tree" ]
                          elif g.Module = "CanonicalFormVocabulary" then
                              Some [ "enc_dflt_l_str"; "enc_dflt_m_str" ]
                          elif g.Module = "CanonicalFormHostsVocabulary" then
                              Some [ "enc_dflt_r_spot" ]
                          else
                              None

                      match reached with
                      | Some names ->
                          Expect.equal
                              (wrappers |> List.map (fun (name, _, _) -> name) |> List.sort)
                              names
                              (sprintf "%s reaches the defaulted wrappers it holds a member at" g.Module)

                          for name, head, body in wrappers do
                              Expect.stringContains
                                  head
                                  "(e: jval num flt)"
                                  (sprintf "%s: `%s` takes the encoding as an argument" g.Module name)

                              Expect.equal
                                  body
                                  "  if v = d then None else Some e"
                                  (sprintf "%s: `%s` only chooses between the encoding and absence" g.Module name)
                      | None ->
                          Expect.isEmpty
                              wrappers
                              (sprintf
                                  "%s reaches no defaulted list, map, record or union member in a suffixed constructor"
                                  g.Module)

          testCase
              "a suffixed constructor's leaf members are DECODED through named, opaque readers, and the round trip cites one value lemma per reader"
          <| fun _ ->
              // Revision 224. Revision 222's decoder wrote every member's read INLINE in the kind's arm,
              // so the round-trip arm's query unfolded sixteen reads inside a seventeen-deep nest of
              // outcomes: 345 units of rlimit for `rt_vkind`'s Grid arm at k=16, red at 40, even
              // when handed each read's value. Each assertion below fails against that emitter (the
              // go-red: no reader is emitted, so 0 where 16 are expected) and holds against this
              // one, whose k=16 round-trip arm discharges at 0.33 units.
              let model = modelOver uiScaleIdl
              let proofs = proofsOver uiScaleIdl

              // The whole text of one top-level definition, up to the next `let` / `and`.
              let definition (name: string) (text: string) =
                  let text = lf text
                  let start = text.IndexOf(sprintf " %s (#num #flt: eqtype)" name)
                  Expect.isTrue (start >= 0) (sprintf "the module declares %s" name)
                  let rest = text.Substring start
                  let stop = Regex.Match(rest.Substring 1, @"(?m)^(and|let|\[@@) ")

                  if stop.Success then
                      rest.Substring(0, stop.Index + 1)
                  else
                      rest

              Expect.equal
                  (Regex
                      .Matches(
                          lf model,
                          @"(?m)^\[@@""opaque_to_smt""\]\nlet rd_vkind__Grid__c[0-9]+ \(#num #flt: eqtype\) \(el: jval num flt\) : Tot \(outcome \(option \(string\)\)\) ="
                      )
                      .Count)
                  16
                  "one top-level, OPAQUE reader per conditional member of the suffixed kind"

              let decoder = definition "dec_vkind" model

              Expect.equal
                  (Regex
                      .Matches(
                          decoder,
                          @"let o[0-9]+ : outcome \(option \(string\)\) = rd_vkind__Grid__c[0-9]+ #num #flt el in"
                      )
                      .Count)
                  16
                  "the decoder APPLIES each reader, where Revision 222's inlined the read"

              Expect.isFalse
                  (decoder.Contains "get_prop \"c00\"")
                  "and no hoisted member's read is left inline in the decoder"

              // A member whose read calls the decoder family (here Wide's list member `i`) cannot be
              // hoisted above the family, and is read inline exactly as before.
              Expect.isFalse
                  (model.Contains "rd_vkind__Wide__i ")
                  "a member whose read reaches the family is not hoisted"

              Expect.stringContains decoder "get_prop \"i\" el" "and is read inline, as Revision 222 read it"

              for m in [ "g"; "h"; "j"; "k" ] do
                  Expect.stringContains
                      model
                      (sprintf "let rd_vkind__Wide__%s (#num #flt: eqtype)" m)
                      (sprintf "Wide's leaf member `%s` has its reader, optional or omit-at-default alike" m)

              Expect.equal
                  (Regex.Matches(proofs, @"(?m)^let rv_vkind__Grid__c[0-9]+ \(#num #flt: eqtype\)").Count)
                  16
                  "one value lemma per reader"

              Expect.stringContains
                  (definition "rv_vkind__Grid__c00" proofs)
                  "reveal_opaque (`%rd_vkind__Grid__c00)"
                  "a value lemma is the only place its reader is looked inside"

              let arm = definition "rt_vkind__Grid" proofs

              Expect.equal
                  (Regex.Matches(arm, @"rv_vkind__Grid__c[0-9]+ #num #flt x;").Count)
                  16
                  "the round-trip arm cites each reader's value lemma"

              Expect.isFalse
                  (Regex.IsMatch(arm, @"\(match f[0-9]+ with \| None -> lk_"))
                  "and carries no presence case of its own for a hoisted member"

              Expect.isTrue
                  (Regex.IsMatch(
                      definition "rt_vkind__Wide" proofs,
                      @"\(match f[0-9]+ with \| None -> lk_vkind__Wide__i__absent"
                  ))
                  "an unhoisted member keeps its two-way citation of the lookups"

              // A vocabulary with no suffixed constructor emits no reader at all — the shape is
              // additive, which is what keeps `DocVocabulary` byte-identical.
              let small = modelOver (gridAt 1)
              Expect.isFalse (small.Contains "rd_") "below the split threshold nothing is hoisted"

          testCase
              "the family recurses on a lexicographic measure, and the rlimit precedent is retired with the shape that needed it"
          <| fun _ ->
              let proofs = proofsOver ReferenceIdl.refIdl

              let heads =
                  lemmaHeads proofs
                  // Revision 639 — an enum's, a string-borne scalar's and a tuple's round trips are top-level: their codecs sit above the family.
                  |> List.filter (fun (_, name) ->
                      not (name.StartsWith "rt_e_" || name.StartsWith "rt_t_" || name.StartsWith "rt_tp"))

              for kw, name in heads do
                  Expect.isTrue (kw = "let rec" || kw = "and") (sprintf "%s is in the one mutual family" name)

              let lex = Regex.Matches(proofs, @"\(decreases %\[[a-z]+; [0-9]\]\)").Count

              Expect.equal
                  lex
                  (List.length heads)
                  "every lemma of the family carries `decreases %[value; tier]` — the split lemmas recurse on the SAME value and differ only in tier"

              Expect.stringContains
                  proofs
                  "#set-options \"--ext context_pruning\""
                  "the one cost option is still in force"

              Expect.isFalse
                  (proofs.Contains "#set-options \"--z3rlimit")
                  "the in-file `--z3rlimit 200` Revision 150 measured at UI scale is gone: the leg's own rlimit is what the split is checked under" ]

// Revision 335 — the operation-coverage clause found `FStarTarget.beyondEnvelope` published with no
// test and no caller: `proofKinds` inlined the same set difference rather than calling it (it calls
// it since Revision 348). These cases hold the two to one relation, so the helper cannot drift from the
// rule it explains.
[<Tests>]
let beyondEnvelopeTests =
    testList
        "Idl.FStarTarget — beyondEnvelope (Revision 335)"
        [ testCase "an expressible kind is in proofKinds exactly when nothing lies beyond the envelope"
          <| fun _ ->
              for g in generated do
                  let kinds = FStarTarget.proofKinds (checkedOf g.Idl) |> Set.ofList

                  for tag in selection g.Idl do
                      Expect.equal
                          (List.isEmpty (FStarTarget.beyondEnvelope (checkedOf g.Idl) tag))
                          (kinds.Contains tag)
                          (sprintf "%s.%s" g.Module tag)

          // Revision 348 — `proofKinds` now CALLS `beyondEnvelope`; this holds the relation over EVERY
          // kind, an inexpressible one included (a tree-op slot), where `beyondEnvelope`
          // answers empty and the kind is out all the same.
          testCase "Revision 348 — on every kind, in proofKinds exactly when expressible and nothing lies beyond"
          <| fun _ ->
              let inexpressible =
                  let t = tinyIdl TOp Required

                  { t with
                      Kinds =
                          t.Kinds
                          @ [ { List.head (tinyIdl TStr Required).Kinds with
                                  Tag = "Plain" } ] }

              for name, idl in
                  (generated |> List.map (fun g -> g.Module, g.Idl))
                  @ [ "inexpressible", inexpressible ] do
                  let kinds = FStarTarget.proofKinds (checkedOf idl) |> Set.ofList
                  let expressible = selection idl |> Set.ofList

                  for k in idl.Kinds do
                      Expect.equal
                          (kinds.Contains k.Tag)
                          (expressible.Contains k.Tag
                           && List.isEmpty (FStarTarget.beyondEnvelope (checkedOf idl) k.Tag))
                          (sprintf "%s.%s" name k.Tag)

              let probe = FStarTarget.proofKinds (checkedOf inexpressible)
              Expect.equal probe [ "Plain" ] "the probe reached both sides: the tree-op kind out, the plain kind in"

          testCase "the relation is not vacuous: a certification kind lies beyond the envelope"
          <| fun _ ->
              // The reference vocabulary's envelope is two scalars, so the rule keeps one of its
              // kinds (the `selection` note above); the others must name what they would add.
              let beyond =
                  selection ReferenceIdl.refIdl
                  |> List.filter (fun tag ->
                      not (List.isEmpty (FStarTarget.beyondEnvelope (checkedOf ReferenceIdl.refIdl) tag)))

              Expect.isNonEmpty beyond "at least one reference kind adds a declared type" ]
