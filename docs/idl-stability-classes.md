# IDL stability classes — one table, two axes

_Phase 127. The classifier is `Fuaran.Core.Idl.Diff` in `Fuaran.Core.Idl.Codegen`; the command is
`fuaran-core-idl` (`Fuaran.Core.Idl.Cli`). This document states what the code decides, for a reader
with no build. External surface guards and corpus gates cite this table rather than each
re-deriving the mapping from the compiler's behaviour._

A change between two `idl.json` revisions has **two independent consequences**, and reading either
one as the other is the mistake this table exists to stop:

- the **wire** consequence — what happens to a document, and to an emitter that produces one;
- the **F#** consequence — what happens to a consumer's source compiled against the generated
  structural layer (`Gen.fsharpTypes` / `Gen.fsharpModuleWith`).

They diverge routinely. An **optional field added** is additive on the wire — every existing
document is byte-unchanged and stays valid — and it still stops every full record literal
compiling, because an F# record literal must name every field whether or not its type is an
`option`. A **`hostSurface` edit** is the same divergence in the other direction: invisible on the
wire, and it moves a generated field's type. A classifier that reported only the first axis would
tell a consumer it repins without source changes, in exactly the cases where it does not.

## Axis 1 — the wire severity

Reported per changed member with the rule it cites (`STABILITY.md`, `VOCABULARY.md` §4).

**A class is a fact about what an OLD document does under the NEW vocabulary** (Revision 304) — whether
it still decodes, to the same value, and re-encodes to the same bytes — and never a fact about the
emitter alone. Each row's rationale names what the old documents do.

| Severity | Meaning |
|---|---|
| `additive` | every previously-valid document stays valid and every previously-conformant emitter stays conformant |
| `breaking-for-emitters` | every old document still decodes, to the same value and the same bytes, and host code written against the old contract now emits a different document (an authoring default removed or moved) — a minor on paper, a break in practice. **Never** the class of a change that makes an old document fail to decode: that is `breaking-wire` (Revision 304) |
| `breaking-wire` | a `/v2/` major event: a document that was valid is not, or its bytes moved |
| `host-surface-only` | not observable on the wire at all — a generated-declaration change |
| `undecided` | the change crosses an **erased** slot (`hosted` / `json` / `opaque`) whose admitted values the artifact deliberately does not state, so the artifact cannot decide it |

## Axis 2 — the F# consequence classes

Each class is named for the **site that stops working**, because that is what a consumer reads in
the compiler output.

| Class | Site | What the consumer sees |
|---|---|---|
| `full-literal-construction` | every full record literal that builds the owner | `FS0764` ("No assignment given for field") on an added field, `FS1129` on a removed one, `FS0001` on a moved type. **Independent of optionality** — `string option` is still a field the literal must name. |
| `exhaustive-match` | every exhaustive `match` over the generated DU | `FS0025` on an added case — a **warning** by default, an error wherever a consumer sets `TreatWarningsAsErrors`, and a `MatchFailureException` at run time on the first value carrying the new case — and `FS0039` on a removed one. |
| `type-name-reference` | every reference to a generated type name | `FS0039`, or the wrong arity, when a whole type leaves or its type parameters move. A type **arriving** is not this class: nothing could have referenced it. |
| `stale-package-slot` | nothing, until the package slot is reused | No compile event at all if the version was **repacked** rather than advanced: a consumer restoring the same version from a warm cache compiles against the new shape and runs against the old one, and the mismatch arrives as an `InvalidCastException` thrown from code that type-checked. It **accompanies** the three classes above — they are what a clean rebuild reports, this is what a stale restore reports instead of them — which is why a shape change wants a fresh version rather than a repack of a slot consumers already hold. |
| `no-generated-shape-change` | — | the generated declarations are unchanged, so no construction, match or reference site moves. |
| `generated-shape-unreadable` | — | the change crosses an erased slot, so whether the generated shape moved cannot be read off the artifact. Reported, never guessed. |

## The mapping

What each change class carries on each axis. Where the two columns differ, the difference is the
point.

<!-- BEGIN GENERATED (Revision 293): rendered by `Diff.mappingTable` from the classifier's descriptor table.
     Do not hand-edit — the test suite holds this section byte-equal to that string; change the rule
     in `Diff.fs` and paste the rendered table. -->
| Change | Wire severity | F# consequence | Classifier case |
|---|---|---|---|
| the artifact's own encoding version | `host-surface-only` | `no-generated-shape-change` | `ArtifactVersionChanged` |
| the declared wire shape | `breaking-wire` | `no-generated-shape-change` | `WireShapeChanged` |
| the hardening vocabulary | `host-surface-only` | `no-generated-shape-change` | `HardenPolicyChanged` |
| a node kind added | `additive` | `exhaustive-match` (a kind is a case of the generated node-kind DU) | `KindAdded` |
| a node kind removed | `breaking-wire` | `exhaustive-match` | `KindRemoved` |
| a node kind renamed (inferred, reported beside the add and the remove it explains) | `breaking-wire` | `no-generated-shape-change` — the add and the remove carry the consequence | `KindRenamed` |
| a kind's category | `host-surface-only` | `no-generated-shape-change` | `KindCategoryChanged` |
| a kind's or a tree-op's annotation set | `additive` on a first marking, `host-surface-only` otherwise | `no-generated-shape-change` — an `Obsolete` attribute moves, which changes which **warnings** a consumer sees, not a shape | `KindAnnotationsChanged` |
| a tree-op added | `additive` | `no-generated-shape-change` — the F# type emitter leaves the op vocabulary unshipped (Revision 703). **This row changes the day that leg lands.** | `OpAdded` |
| a tree-op removed | `breaking-wire` | `no-generated-shape-change` — as for a tree-op added | `OpRemoved` |
| a union added | `additive` | `no-generated-shape-change` — nothing could have referenced it | `UnionAdded` |
| a union removed | `breaking-wire` | `type-name-reference` | `UnionRemoved` |
| a union case added | `additive` | `exhaustive-match` | `UnionCaseAdded` |
| a union case removed | `breaking-wire` | `exhaustive-match` | `UnionCaseRemoved` |
| a union's type parameters moved | `host-surface-only` — the wire carries no type arguments | `type-name-reference` (the wrong arity) | `UnionParamsChanged` |
| a union's transparent case | `breaking-wire` | `no-generated-shape-change` | `UnionTransparencyChanged` |
| a union's tag-naming rule | `breaking-wire` | `no-generated-shape-change` | `UnionTagRuleChanged` |
| a union case's case-level host codec | `undecided` | `full-literal-construction` — the host case's payload is the codec's | `UnionCaseHostedChanged` |
| an enum added | `additive` | `no-generated-shape-change` | `EnumAdded` |
| an enum removed | `breaking-wire` | `type-name-reference` | `EnumRemoved` |
| an enum case added | `additive` | `exhaustive-match` | `EnumCaseAdded` |
| an enum case removed | `breaking-wire` | `exhaustive-match` | `EnumCaseRemoved` |
| an enum's **host** case names moved | `host-surface-only` | `exhaustive-match` | `EnumHostMappingChanged` |
| an enum case's annotation set | `additive` on a first marking, `host-surface-only` otherwise | `no-generated-shape-change` — an `Obsolete` attribute moves, which changes which **warnings** a consumer sees, not a shape | `EnumCaseAnnotationsChanged` |
| an enum case's alias list | `additive` when no alias is withdrawn, `breaking-wire` otherwise | none | `EnumCaseAliasesChanged` |
| a record added | `additive` | `no-generated-shape-change` | `RecordAdded` |
| a record removed | `breaking-wire` | `type-name-reference` | `RecordRemoved` |
| a record's type parameters moved | `host-surface-only` — the wire carries no type arguments | `type-name-reference` (the wrong arity) | `RecordParamsChanged` |
| a **required** field added — every old document lacks it and is refused | `breaking-wire` | `full-literal-construction` | `FieldAdded` |
| an **optional** field added | `additive` | `full-literal-construction` | `FieldAdded` |
| a **host-only** field added | `host-surface-only` | `full-literal-construction` | `FieldAdded` |
| a field removed | `breaking-wire`; `host-surface-only` for a host-only field | `full-literal-construction` | `FieldRemoved` |
| a field's type moved | `breaking-wire` | `full-literal-construction` | `FieldTypeChanged` |
| a field's type **widened from `int` to `float`** (anywhere in it — a list element, a map value, a union argument) | `additive` | `full-literal-construction` | `FieldTypeChanged` |
| a field's type moved across an **erased** slot (`hosted` / `json` / `opaque`), at any depth — a list element, a map value, a union argument | `undecided` | `generated-shape-unreadable` | `FieldTypeChanged` |
| a field's type **written differently and the same at every instantiation reached** — a reference applying other type arguments, or a generic declaration's member naming a type parameter where it named a type | `host-surface-only` | `full-literal-construction` | `FieldTypeRestated` |
| a field's optionality moved **into or out of** `optional` | `breaking-wire` when it became required (old documents that omitted it are refused); `additive` when `required` became `optional` (every old document carries it and re-encodes identically; the consumer that relied on presence meets absence only from a new emitter — host lag); `breaking-wire` between `optional` and `omitDefault` (absence changes meaning, or a default-valued member stops re-encoding) | `full-literal-construction` | `FieldOptionalityChanged` |
| a field's optionality moved **between** `required` and `omitDefault`, or its identity default moved | `breaking-wire` — becoming required refuses the old documents that omitted it; becoming omit-at-default, or moving the default, re-encodes every old document sitting on the default without the member (omit-at-default is wire-visible) | `full-literal-construction` on a kind field with no authoring default — `mk<Kind>` takes a parameter for every required field, so the parameter leaves or arrives — else `no-generated-shape-change` | `FieldOptionalityChanged` |
| a field crossed the **host-only** boundary | `breaking-wire` | `full-literal-construction` when it crossed `optional` too, else `no-generated-shape-change` | `FieldOptionalityChanged` |
| a `fn` slot's `hostSurface` block moved | `host-surface-only` | `full-literal-construction` when its `fsharp` signature moved, else `no-generated-shape-change` | `FieldHostSurfaceChanged` |
| a **hosted** slot's `hostSurface` block moved — its host type, its `encode` or its `decode` | `undecided` | `full-literal-construction` when its `fsharp` type moved, else `no-generated-shape-change` | `FieldHostSurfaceChanged` |
| a field's annotation set | `additive` on a first marking, `host-surface-only` otherwise | `no-generated-shape-change` — an `Obsolete` attribute moves, which changes which **warnings** a consumer sees, not a shape | `FieldAnnotationsChanged` |
| a union case's annotation set | `additive` on a first marking, `host-surface-only` otherwise | `no-generated-shape-change` — an `Obsolete` attribute moves, which changes which **warnings** a consumer sees, not a shape | `UnionCaseAnnotationsChanged` |
| a union's, a record's or an enum's own annotation set | `additive` on a first marking, `host-surface-only` otherwise | `no-generated-shape-change` — an `Obsolete` attribute moves, which changes which **warnings** a consumer sees, not a shape | `TypeAnnotationsChanged` |
| a record's or a union's inline layout | `breaking-wire` | `no-generated-shape-change` | `TypeLayoutChanged` |
| a field's alias list | `additive` when no alias is withdrawn, `breaking-wire` otherwise | none | `FieldAliasesChanged` |
| a field's presence condition | `breaking-wire` | none | `FieldPresenceChanged` |
| a field's declared keyed position | `host-surface-only` | `no-generated-shape-change` — the witness's `children` and keyed walk move a slot between them; no declaration's shape moves | `FieldKeyedChanged` |
| an authoring default added | `additive` | `full-literal-construction` when the field is required — `mk<Kind>` loses the parameter, so every call site moves — else `no-generated-shape-change` | `DefaultAdded` |
| an authoring default removed | `breaking-for-emitters` | `full-literal-construction` when the field is required — `mk<Kind>` gains the parameter — else `no-generated-shape-change` | `DefaultRemoved` |
| an authoring default changed | `breaking-for-emitters` | `no-generated-shape-change` — the parameter list is unchanged, the constructor's body is not | `DefaultChanged` |
| a declared support entry (`support.json`) added, removed or changed — a doc block, a splice, a case refine, a kind projection, the host prelude | `host-surface-only` — host-language source the generator splices, never on the wire | `full-literal-construction` for a kind projection or the type splice (generated declarations move), else `no-generated-shape-change` | `SupportChanged` |
| a contract added | `additive` | `no-generated-shape-change` — no F# is generated for a contract | `ContractAdded` |
| a contract removed | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `ContractRemoved` |
| a contract method added | `additive` | `no-generated-shape-change` — no F# is generated for a contract | `MethodAdded` |
| a contract method removed | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `MethodRemoved` |
| an argument added to a contract method, **optional or declared with a default** | `additive` | `no-generated-shape-change` — no F# is generated for a contract | `ArgumentAdded` |
| a **required** argument added to a contract method | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `ArgumentAdded` |
| an argument removed from a contract method (a rename is a removal and an addition) | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `ArgumentRemoved` |
| a contract method's arguments reordered | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `ArgumentsReordered` |
| a contract argument's type moved | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `ArgumentTypeChanged` |
| a contract argument's type, or a method's result, moved across an **erased** slot (`hosted` / `json` / `opaque`), at any depth | `undecided` | `no-generated-shape-change` — no F# is generated for a contract | `ArgumentTypeChanged` |
| a contract argument loosened from `required` to optional or to a declared default | `additive` | `no-generated-shape-change` — no F# is generated for a contract | `ArgumentOptionalityChanged` |
| any other move of when a caller may leave a contract argument out (newly required; a changed default) | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `ArgumentOptionalityChanged` |
| a contract argument's bound withdrawn, or widened within its kind | `additive` | `no-generated-shape-change` — no F# is generated for a contract | `ArgumentConstraintChanged` |
| a contract argument's bound newly declared, narrowed, or changed in kind | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `ArgumentConstraintChanged` |
| a contract method's result moved (a result declared or withdrawn included) | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `MethodResultChanged` |
| a contract method's shape moved (`call` / `stream` / `job`) | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `MethodShapeChanged` |
| a contract method's effect class moved | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `MethodEffectChanged` |
| an authority value removed from a contract method | `additive` | `no-generated-shape-change` — no F# is generated for a contract | `MethodAuthorityChanged` |
| an authority value added to a contract method (a widened requirement) | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `MethodAuthorityChanged` |
| a schema version added to those a contract method serves | `additive` | `no-generated-shape-change` — no F# is generated for a contract | `MethodServesChanged` |
| a schema version withdrawn from those a contract method serves | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `MethodServesChanged` |
| a contract method gains a destination, loses `idempotent`, has a rate limit declared or tightened, or gains a permission to record its arguments or its result (whatever else it withdraws) | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `MethodPromiseChanged` |
| a contract method loses its destination, gains `idempotent`, has its rate limit withdrawn or loosened, or withdraws a permission to record and gains none | `additive` | `no-generated-shape-change` — no F# is generated for a contract | `MethodPromiseChanged` |
| a contract method's read policy moved, in any direction | `breaking-wire` | `no-generated-shape-change` — no F# is generated for a contract | `MethodPromiseChanged` |
| a contract's, method's or argument's description, or a method's audit kind | `host-surface-only` | `no-generated-shape-change` — no F# is generated for a contract | `ContractHostFactChanged` |
<!-- END GENERATED -->

**The table is the classifier's own (Revision 293).** Every row above is rendered from the one
descriptor table in `Fuaran.Core.Idl.Diff` that `classify`, `consequences`, the report's sort order,
its one-line summaries and the three §11 family predicates are all projections of — so a rule
corrected once is corrected everywhere it is read, and a row this document shows cannot say
something the code does not decide. Three rows read differently from the hand-copied table that
preceded it, and in each the code was right and the copy had drifted: a union's type parameters
moving is `host-surface-only` (the wire carries no type arguments), an `omitDefault` field becoming
`required` was `breaking-for-emitters` (Revision 304 corrected that: see below), and a
type change across an erased slot is `undecided` at ANY depth — the rule used to test the
top-level tag alone, so a `list` of `hosted` values reported `breaking-wire` where this document
said undecided. Two consequence rows are new rather than corrected: an authoring default added to
or removed from a **required** field moves `mk<Kind>`'s parameter list — the generated smart
constructor takes a parameter for every required field with no default — so it is a construction
break at every call site, where the axis used to read `no-generated-shape-change` for every
default change — and a kind field moving into or out of `required` with no default to stand in is the
same parameter arriving or leaving, which the property found the moment it read the constructors. The property test that holds the consequence axis to the generator's output
reads the emitter that emits the constructors (`Gen.fsharpModule`), not the type emitter alone,
which emits none.

**The two corrected rules (Revision 252).**

- **Int to float is a widening, and a widening is `additive`.** A float slot admits every integer
  literal, and a whole float renders as the same digits, so every document the old vocabulary
  admitted decodes and re-encodes byte-identically under the new one, and every emitter that
  conformed (writing integers) still conforms. That is this table's definition of `additive`, not of
  `breaking-for-emitters`, whose defining case is host code emitting differently over unchanged old
  documents (since Revision 304; it read "an old emitter's output becoming invalid", which is a wire
  break when the old documents themselves stop decoding). The cost
  is the one a new enum case has: host lag — a decoder that predates the widening refuses `2.5` —
  and the report says so. The rule used to read "a value that decoded no longer does", which is
  false for this one change. The narrowing (`float` to `int`) and every other retype stay
  `breaking-wire`.
- **A hosted slot's codec is its wire form, so moving it is `undecided`.** The artifact states what a
  hosted slot's codec is called, never what it writes, so a different `encode` or `decode` — or a
  different host type under the same codec names, which is a different function — can move every
  document's bytes with nothing in the artifact to show it. The rule used to call that
  `host-surface-only` (exit 0), a false absorbable; it is now `undecided` (exit 4) with the checks a
  human runs. A `fn` slot's block stays `host-surface-only`: a closure is the fixed sentinel on the
  wire whatever its signature says. On the F# axis both are decided rather than reported unreadable —
  the block states the host type outright, so the generated field moves exactly when `fsharp` does.

**Graded by what old documents do (Revision 304).** The classifier used to grade tightening as a minor
and loosening as a major — the inverse of this table's own definitions — because it asked what an
EMITTER does rather than what a stored document does:

- **A required field added, and any tightening to `required`, is `breaking-wire`.** Every document
  written under the previous vocabulary that omitted the member — all of them, for an added field —
  is refused by the decoder (`required field '<name>' is absent`), and an authoring default never
  fills on decode. As a minor it let a `Behind` consumer tolerate the profile and then refuse every
  stored document of the kind: the `/v2/` event published as a minor.
- **`required` to `optional` is `additive`.** Every old document carries the member, decodes to the
  same value and re-encodes byte-identically; every old emitter writes it, so stays conformant. The
  consumer that relied on presence meets absence only in a document a NEW emitter writes, and a
  decoder that predates the change refuses that document — host lag, as for a new enum case, which
  the minor's `Behind` already means. On the F# axis the member becomes an `option`
  (`full-literal-construction`).
- **`required` to `omitDefault` stays `breaking-wire`.** The decoder reads a member sitting on the
  default and the encoder then omits it, so every stored document carrying the default value
  re-encodes to different bytes — the argument the moved-identity-default row already rests on.
- **Int to float is `additive`** (Revision 252, below), and is the same test passed: old documents
  decode and re-encode byte-identically under the widened vocabulary.
- **A type parameter and a type argument are graded at the instantiation** (Revision 732), for a union
  and a record alike. The wire carries no type argument, so a type that is only WRITTEN differently
  moves no document: a parameter no member names added or removed, a parameter renamed, a
  declaration made generic and applied at the type it held, an argument changed where no member holds
  the parameter. Each is `host-surface-only` (`FieldTypeRestated`, and `UnionParamsChanged` /
  `RecordParamsChanged` for the list itself). What decides is the type each member is at the
  arguments a reference applies, over every instantiation the two revisions reach from a kind, an
  op, the node envelope, a declaration that declares no parameter, or a contract method. So an
  argument changed where a member holds the parameter is a type change of that member
  (`breaking-wire`, or `additive` for an `int` widened to `float`), and two parameters exchanged
  under references written as before are `breaking-wire` at the member, though no reference moved.
  A member whose written type moved in a generic declaration no reference reaches is graded as
  changed. So is a generic declaration's member whose written type moved, in a revision pair where
  either revision reaches infinitely many instantiations of its generic declarations (a recursion
  that grows its type argument), more than 4096, or instantiations holding more than 65536 nodes
  between them: there is then no reach to read a restated member at, so a member only restated
  beside such a declaration is `breaking-wire` too. And so is a type that itself reaches
  infinitely many instantiations, more than 4096, or more than 65536 nodes, which cannot be compared
  to its end. A contract method's argument and result types are compared as written.

The evolution differential in `tests/Fuaran.Core.Tests/IdlStabilityClassTests.fs` holds the rows to
that definition: it decodes sampled old documents under each perturbed vocabulary — an optional or a
required field added, a field tightened, loosened, widened or narrowed — through the interpreter and
the generated TypeScript decoder, and asserts that the class predicts what both do. The proof leg
states the same thing as a theorem (`field_additive_monotone` in `proofs/WireVersioning.fst`): every
field-add row the classifier keeps off the major leaves every old document decoding identically.

## The verdict class, and what a gate does with it

One word per revision pair, which is what a gate branches on.

| Class | When | Exit code |
|---|---|---|
| `unchanged` | no rows — the two revisions describe the same contract | 0 |
| `host-surface` | rows, none of them observable on the wire | 0 |
| `additive` | every wire-observable row is additive | 0 |
| `breaking` | at least one row breaks the wire, or breaks emitters | 3 |
| `undecided` | at least one row the artifact cannot decide | 4 |

`undecided` takes precedence over every other class. Reporting the decidable remainder as the
answer is how a `/v2/` event gets published as a minor.

Three codes rather than a boolean, because "I cannot tell" and "this breaks" want different
handling: collapsing them is how the erased-slot case gets treated as a break, and how the report
stops being read.

## The wire-profile bump

`Diff.bumpProfile` applies `Versioning.bump` to the classification, so the profile grammar
(`<name>@<major>.<minor>`) and the additive-vs-breaking rule stay in one place with one definition:

- a `breaking-wire` row **retires** a member, so the major moves and the minor resets — an older
  consumer negotiating the profile becomes `Foreign` and must refuse rather than mis-decode;
- `additive` and `breaking-for-emitters` rows **introduce** members, so the minor moves. The second
  reads oddly until you ask whose profile it is: every existing document still decodes, to the same
  bytes, so a consumer is `Behind` and tolerates by the must-ignore-but-preserve rule, and the minor
  is the honest answer to *that* question. What it cannot carry is that emitters need a coordinated
  bump, which is why the verdict reports that separately instead of calling the format broken. A row
  under which an old document stops decoding is never one of these: a required field added is
  `breaking-wire` and moves the major (Revision 304);
- `host-surface-only` rows move no profile at all;
- an **undecided** verdict yields **no profile**. Not the base profile unchanged, and not a minor:
  either would hand a caller a number to publish for a revision whose class nobody has established.
  The one exception is a decided `breaking-wire` row beside the undecided ones: nothing outranks the
  major it names, so no check of the undecided rows can lower it, and the bump is that major
  (Revision 710). The verdict class stays `undecided` there, because the rows are still unchecked.

## The generated-artefact stamp

_Phase 505._ Every artefact the generator emits for a vocabulary (the F# structural layer, the
TypeScript module and its declarations, the F* model, its proofs and the vectors module) opens with
ONE stamp, written by one renderer:

```
// GENERATED by Fuaran.Core.Idl.Codegen — F# structural layer. Do not edit by hand: regenerate it from its inputs.
// vocabulary: sha256:<64 hex>
// emission: sha256:<64 hex>
```

(the F* targets carry the same lines in a leading `(*` … `*)` block; the vectors module carries one
`vocabulary` line per model it states facts over). **The policy is a content hash, never a
version.** `vocabulary` is a SHA-256 over the vocabulary's canonical `idl.json` value, so it moves
with any change to the IDL a `fuaran-core-idl` diff would see, docs included, and not with an
authored reorder the artefact ignores. `emission` is a SHA-256 over every byte below the stamp, so
every other input (the kind selection, the module name, the declared support, the requested
derivations) moves it exactly when it moves the emission. A generator release that emits the same
bytes leaves every committed artefact byte-identical; before Revision 505 the F# header named the
package version, and each version cut re-stamped every committed module with nothing else moved.

What that means for a consumer's drift guard: a regeneration that changes a committed artefact's
stamp always means a real change, either to the vocabulary (the `vocabulary` line) or to the emitted
source (the `emission` line and the bytes below it). A stamp whose `emission` hash does not match the
bytes below it marks a hand edit, detectable from the file alone. The AI scaffold's provenance header
is written by the same renderer, keyed by the source wire's hash and the actor. The JSON schema
carries no stamp (JSON has no comment syntax, so a stamp would be a member of the schema document
itself, and no header grammar existed there to unify), and `support.json`'s `version` is that document's encoding version, which this policy does
not govern.

## Using the command

<!-- BEGIN USAGE (Revision 526): `fuaran-core-idl --help`, rendered from the command's verb table. Do not edit by hand — `IdlStabilityClassTests` holds this block byte-equal to the command's output. -->
```
fuaran-core-idl — the IDL stability classifier over two `idl.json` revisions.

USAGE
  fuaran-core-idl classify <before.json> <after.json> [--manifest <manifest.json>]
                           [--expect <class>] [--support-before <support.json>]
                           [--support-after <support.json>]
  fuaran-core-idl table
  fuaran-core-idl spike-proposal <proposal.json> --idl <idl.json> [--corpus <dir>]
                                 [--out <report.md>] [--seed <int>] [--vectors <int>]
  fuaran-core-idl --help

CLASSIFY
  Reads two committed artifact revisions and prints the advisory report — the
  wire severity of every changed member with the reason it applies, the host
  obligations it raises — then the verdict block: the class, the wire-profile
  evolution, whether emitters break, and the F# consequence classes a consumer
  compiled against the generated structural layer meets.

  Advisory. Nothing is written, no version is bumped and no build is gated.

  Exits 0 unchanged / host-surface / additive — a consumer absorbs it by
  repinning; 3 breaking — the wire moved, or a conformant emitter stops
  conforming; 4 undecided — a change crosses an erased slot the artifact does
  not describe. With --expect: 0 match, 1 mismatch — an assertion has two
  outcomes, and sharing the branching codes would make a passing assertion
  indistinguishable from a break.

  --manifest         the vocabulary's manifest, read ONLY for its host roster (`hosts`).
                     Omitted, or without `hosts`, no host is obliged by name and the
                     report says so.
  --expect           assert the verdict class. Exits 0 on a match, 1 on a mismatch.
                     One of: unchanged | host-surface | additive | breaking | undecided
  --support-before   each side's declared support (support.json), both or neither: a doc
                     block, splice, case refine, kind projection or prelude that moved is
                     then a host-surface row instead of reading as `unchanged`.
  --support-after    the other side's, with --support-before.

TABLE
  Prints the F# consequence table — the classes and the reason each applies.
  External surface guards and corpus gates cite this table rather than each
  re-deriving the mapping from the compiler's behaviour. Exits 0.

SPIKE-PROPOSAL
  Prices a vocabulary-change proposal against the vocabulary in --idl without
  cutting a branch or writing a declaration: the delta is applied to an
  in-memory copy and four legs run — generate (every backend), corpus, fuzz
  and candidates — then the stability cost is reported.

  Exits 0 every leg passed, 1 a leg failed. A green exit removes one
  objection; it is never a recommendation.

  --idl       the vocabulary the proposal is priced against.
  --corpus    the directory holding the `nodes/` family; without it the corpus leg
              reports not-checked and the run is not green.
  --out       write the report there instead of printing it.
  --seed      the fuzz leg's seed (default 20260826).
  --vectors   the fuzz leg's vector count (default 200).

REFUSALS
  Every verb refuses the same way: one line on stdout, `fuaran-core-idl: <sentence>`,
  and exit 2 — bad usage (an unknown verb or flag, a missing argument or value, a flag
  given twice, a non-integer --seed or --vectors), an input that did not read or parse,
  or an output that could not be written. 2 is none of the verdict codes: the tool
  reached no verdict, and a gate must not read it as one.
```
<!-- END USAGE -->

Two calling shapes, because a gate is in one of two positions. Without `--expect` it classifies
whatever the pull brought and the caller branches on the exit code above. With `--expect <class>`
it asserts a class the author declared, exiting 0 on a match and 1 on a mismatch, printing both
sides — that is the form that belongs in a `run.ps1`, because it is the form that can go red for
the right reason.

`--manifest` names the vocabulary's own manifest, read only for its host roster (`hosts`). The roster
is that and nothing else (Revision 252): without a manifest, or with one that declares no `hosts`, no
host is obliged by name and the report says so, rather than falling back to one vocabulary's hosts
for every vocabulary. The UI tier's own §11 rows (its corpus, its veneers, its spec document) follow
its reference host `fuaran` when a roster declares it.

Everything is written to stdout, refusals included, so a gate that captures the output gets the
whole record in one stream. A refusal — bad usage, an unreadable file, an artifact that did not
parse — is one line, `fuaran-core-idl: <sentence>`, and exits **2**, which is deliberately not one
of the verdict codes: the tool reached no verdict, and a gate must not read that as one.

**One refusal channel, whichever verb refused (Revision 526).** Until then `spike-proposal` was the
exception: moved in from the repository's test runner at Revision 230 with its own parser, it kept
refusing on stderr. The convention was decided rather than carried: a downstream generation step
that drives the tool now reads one refusal shape on one stream, whichever verb failed, and nothing
depends on how the calling shell treats a native command's stderr. The tool writes nothing to
stderr. Every verb's arguments are read by ONE strict parser from the verb's own declaration, the
same table the usage above is rendered from — an unknown flag, a flag without its value, a flag
given twice and a non-integer `--seed` / `--vectors` are refused, never ignored — and every exit
code is the one it was.

The classification is **advisory**, as the classifier has been since ref-700. Nothing here writes
a file, bumps a version or gates a build on its own account; a gate that wants to stop is the one
that reads the exit code. A classifier that applied itself would make the hand-declared
classification unfalsifiable, which is what the retroactive validation
(`docs/idl-diff-retroactive-validation.md`) depends on not being true.

## How the claims are held

The **command** is exercised as a command, over three committed fixture artifacts, by the
repository's ordinary test suite — both calling shapes, both directions of the `--expect`
assertion, and every refusal path. It shells the built assembly rather than calling its entry point
in-process, because an exit code returned by a function is not evidence about a process. The
fixtures are generated from the same declarations the in-process legs use, with a guard that fails
naming the regeneration command when a committed file and its declaration disagree — so the command
can never be certified against bytes nothing produces.

The compile claims are **compiled**, not asserted: two legs of
`tests/Fuaran.Core.Tests/IdlStabilityClassTests.fs` spawn the real compiler over the real generator
output and read its verdict, each in both directions — the perturbed consumer must fail *and* the
adapted consumer must pass — so a leg that has stopped measuring anything is visible rather than
green. Beside them, a property over every declared perturbation asserts that the consequence
reported tracks what the generator's **output** structurally exhibits (a record member moved, a DU
case moved), read off the emitted text rather than re-derived from the IDL; restating the mapping in
the assertion would certify the test against itself.
