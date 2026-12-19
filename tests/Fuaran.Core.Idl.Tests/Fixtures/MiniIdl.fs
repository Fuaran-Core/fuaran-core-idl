module Fuaran.Core.Tests.MiniIdl

open Fuaran.Core.Idl

// ---------------------------------------------------------------------------
// The mini UI IDL — a reference vocabulary for the IDL engine tests (Revision 230).
//
// It began as the inversion spike's vocabulary (Phases 316 and 317) and lived in
// a `src/` project of its own; Revision 230 took that project out of `src/` and kept
// here what the suite certifies against. Seven kinds — Heading, Badge, Button,
// Metric, Markdown, Box (a layout with children and nesting) and Tabs — and a
// *parameterised* value-union `Binding<'T>`: one definition that, instantiated at
// `float` (Metric.value) and `bool` (Button.disabled), produces the right wire
// for both. Value-unions: TextSource / Binding<'T> / Format / Action / Layout.
//
// It is the only vocabulary in the suite that declares a transparent union (the
// bare-string `TextSource.Literal`), so the tests that need that shape read it
// from here. `MiniGenerated.fs` is the F# emitted from it, committed and checked
// for drift by `IdlSpikeTests`.
// ---------------------------------------------------------------------------


/// The mini UI IDL — the canonical source the codec is driven from.
let miniIdl: Idl =
    { Contracts = []
      Enums =
        [ Declare.enumOf "HeadingVariant" [ "Standard"; "Subtle"; "Display" ]
          Declare.enumOf "Emphasis" [ "Normal"; "Strong"; "Subtle" ]
          Declare.enumOf "ToneVariant" [ "Default"; "Brand"; "Positive"; "Caution"; "Critical"; "Info" ]
          Declare.enumOf "Appearance" [ "Auto"; "Solid" ]
          Declare.enumOf "StyleWeight" [ "Standard"; "Light"; "Heavy" ]
          Declare.enumOf "Orientation" [ "Horizontal"; "Vertical" ]
          Declare.enumOf "BoxRole" [ "Dashboard"; "Section"; "Group" ] ]
      Unions =
        [ { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
            Name = "TextSource"
            Params = []
            Cases =
              [ { Hosted = None
                  Tag = "Literal"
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
          // The parameterised union — `Binding<'T>`; `'T` flows into the case fields.
          { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
            Name = "Binding"
            Params = [ "T" ]
            Cases =
              [ { Hosted = None
                  Tag = "Static"
                  Fields =
                    [ { Name = "value"
                        Type = TVar "T"
                        Opt = Required
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty } ]
                  Annotations = Annotations.Empty }
                { Hosted = None
                  Tag = "State"
                  Fields =
                    [ { Name = "defaultValue"
                        Type = TVar "T"
                        Opt = Required
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty }
                      { Name = "key"
                        Type = TStr
                        Opt = Required
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty } ]
                  Annotations = Annotations.Empty }
                // Revision 689 spike, leg 3 — a closure whose signature mentions the
                // union's OWN type parameter rather than `'Msg`. It is here to prove
                // the `'Msg` fixpoint does not over-reach: `Binding<'T>` must stay
                // msg-free, exactly as the hand-written tier keeps it (which obj-erases
                // at `LocalBinding.OnCommit` for the same reason).
                { Hosted = None
                  Tag = "Computed"
                  Fields =
                    [ { Name = "fn"
                        Type =
                          TFn
                              { FSharp = "obj -> 'T"
                                TypeScript = "(ctx: unknown) => T"
                                // A `'T` cannot be conjured at decode. The hand-written
                                // decoder threads a real placeholder value per type
                                // parameter (`bindingGeneric<'T> … placeholder …`); the
                                // generated one has no such channel yet, so the spike
                                // records the gap rather than papering over it.
                                Placeholder = "(fun _ -> Unchecked.defaultof<'T>)" }
                        Opt = Required
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty } ]
                  // Revision 113 — the spike's declared-annotation fixture, on the same
                  // footing as Revision 676's `Action.Notify` (added so the generative
                  // sweep exercised `TJson` at all): compiling `Generated.fs` is what
                  // proves the emitted `[<Obsolete>]` is valid F# where the emitter
                  // puts it — INLINE after the bar, inside a `[<RequireQualifiedAccess>]`
                  // `and`-group member that is generic in `'T`.
                  //
                  // And it is TRUE of this case rather than decorative. `Computed`'s
                  // entire content is a closure: the encoder writes the fixed
                  // `"<closure>"` sentinel without reading it and the decoder restores
                  // the declared placeholder, so what survives a wire boundary is the
                  // shape and never the function. That is the same fact `Action.Dispatch`
                  // carries in the real vocabulary, which is the case this annotation set
                  // was asked for.
                  Annotations =
                    { Annotations.Empty with
                        InProcessOnly = true } } ]
            Annotations = Annotations.Empty
            Discrimination = UnionDiscrimination.Tagged }
          { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
            Name = "Format"
            Params = []
            Cases =
              [ { Hosted = None
                  Tag = "Currency"
                  Fields =
                    [ { Name = "code"
                        Type = TStr
                        Opt = Required
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty } ]
                  Annotations = Annotations.Empty }
                { Hosted = None
                  Tag = "Percent"
                  Fields =
                    [ { Name = "decimals"
                        Type = TInt
                        Opt = Required
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty } ]
                  Annotations = Annotations.Empty } ]
            Annotations = Annotations.Empty
            Discrimination = UnionDiscrimination.Tagged }
          { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
            Name = "Action"
            Params = []
            Cases =
              [ { Hosted = None
                  Tag = "Chain"
                  Fields =
                    [ { Name = "ops"
                        Type = TList(TUnion("Action", []))
                        Opt = Required
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty } ]
                  Annotations = Annotations.Empty }
                // Revision 676 — a `TJson` case, present so the GENERATIVE cross-host
                // test actually exercises the JSON passthrough. Without it the spike
                // vocabulary has no `TJson` anywhere and both new legs (F# `id` /
                // `dJson`, TS `encJson`) would ship unverified across hosts. No fixed
                // fixture uses it, so the vendored snapshots are unchanged.
                { Hosted = None
                  Tag = "Notify"
                  Fields =
                    [ { Name = "channel"
                        Type = TStr
                        Opt = Required
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty }
                      { Name = "payload"
                        Type = TJson
                        Opt = Required
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty } ]
                  Annotations = Annotations.Empty } ]
            Annotations = Annotations.Empty
            Discrimination = UnionDiscrimination.Tagged }
          // Fuaran-UI 0.2.0 Box unification: Dashboard/Card/Stack/GridLayout → one `Box`
          // kind with `role` + a `layout` mode (Auto / Flex{direction,wrap} / Grid{cols}).
          { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
            Name = "LayoutMode"
            Params = []
            Cases =
              [ { Hosted = None
                  Tag = "Auto"
                  Fields = []
                  Annotations = Annotations.Empty }
                { Hosted = None
                  Tag = "Flex"
                  Fields =
                    [ { Name = "direction"
                        Type = TEnum "Orientation"
                        Opt = Required
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty }
                      { Name = "wrap"
                        Type = TBool
                        Opt = OmitDefault(VBool false)
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty } ]
                  Annotations = Annotations.Empty }
                { Hosted = None
                  Tag = "Grid"
                  Fields =
                    [ { Name = "cols"
                        Type = TInt
                        Opt = Required
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty }
                      { Name = "templateColumns"
                        Type = TStr
                        Opt = Optional
                        Aliases = []
                        Keyed = false
                        Presence = None
                        Annotations = Annotations.Empty } ]
                  Annotations = Annotations.Empty } ]
            Annotations = Annotations.Empty
            Discrimination = UnionDiscrimination.Tagged } ]
      Kinds =
        [ { Tag = "Heading"
            Category = "Display"
            Annotations = Annotations.Empty
            Fields =
              [ { Name = "level"
                  Type = TInt
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "text"
                  Type = TUnion("TextSource", [])
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "variant"
                  Type = TEnum "HeadingVariant"
                  Opt = OmitDefault(VEnum "Standard")
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty } ] }
          { Tag = "Badge"
            Category = "Display"
            Annotations = Annotations.Empty
            Fields =
              [ { Name = "label"
                  Type = TUnion("TextSource", [])
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty } ] }
          { Tag = "Button"
            Category = "Input"
            Annotations = Annotations.Empty
            Fields =
              [ { Name = "disabled"
                  Type = TUnion("Binding", [ TBool ])
                  Opt = Optional
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "icon"
                  Type = TStr
                  Opt = Optional
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "label"
                  Type = TUnion("TextSource", [])
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "onClick"
                  Type = TUnion("Action", [])
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty } ] }
          { Tag = "Metric"
            Category = "Display"
            Annotations = Annotations.Empty
            Fields =
              [ { Name = "emphasis"
                  Type = TEnum "Emphasis"
                  Opt = OmitDefault(VEnum "Normal")
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "format"
                  Type = TUnion("Format", [])
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "icon"
                  Type = TStr
                  Opt = Optional
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "label"
                  Type = TUnion("TextSource", [])
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "subtext"
                  Type = TUnion("TextSource", [])
                  Opt = Optional
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "trend"
                  Type = TUnion("Binding", [ TFloat ])
                  Opt = Optional
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "trendFormat"
                  Type = TUnion("Format", [])
                  Opt = Optional
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                // Fuaran-UI 0.2.x renamed Metric's binding slot `source` → `value`. Declared in
                // Ordinal key order (the TS backend emits in author order — no key sort).
                { Name = "value"
                  Type = TUnion("Binding", [ TFloat ])
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "weight"
                  Type = TEnum "StyleWeight"
                  Opt = OmitDefault(VEnum "Standard")
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty } ] }
          // Revision 119 follow-up (operator, 2026-09-02) — a FIXTURE-SCOPED deprecation, so the
          // `Obsolete`-bearing kind placement is COMPILED in-repo rather than only pinned by
          // exact-text emitter assertions. This vocabulary has no real retirement; the message
          // says so, and no test constructs `MarkdownSpec` through the generated module.
          { Tag = "Markdown"
            Category = "Display"
            Annotations =
              { Annotations.Empty with
                  Deprecated =
                      Some
                          { Replacement = None
                            Message =
                              Some
                                  "fixture-scoped: this spike vocabulary retires nothing; the marking exists so the kind-level Obsolete placement compiles" } }
            Fields =
              [ { Name = "text"
                  Type = TUnion("TextSource", [])
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty } ] }
          // The unified `Box` container (was `Card` / `Stack` / `GridLayout` / `Dashboard`).
          //
          // Revision 119 — annotated at KIND level, for the reason `Binding.Computed` and
          // `Tabs.onCommit` are annotated at case and field level: it is TRUE of this
          // vocabulary — the line above already records that `Box` is the 0.2.0
          // unification, so `0.2.0` is the version the kind first appeared in — and
          // compiling `Generated.fs` is what proves the emitted doc block is valid F# in
          // the placement this phase adds, above an `and`-joined member of the
          // type-recursion group. `Since` earns no attribute, by design: there is nothing
          // for a compiler to say about a fact concerning the past.
          { Tag = "Box"
            Category = "Layout"
            Annotations =
              { Annotations.Empty with
                  Since = Some "0.2.0" }
            Fields =
              [ { Name = "children"
                  Type = TList TNode
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "heading"
                  Type = TUnion("TextSource", [])
                  Opt = Optional
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "layout"
                  Type = TUnion("LayoutMode", [])
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "role"
                  Type = TEnum "BoxRole"
                  Opt = OmitDefault(VEnum "Group")
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty } ] }
          // ── Revision 689 spike, legs 1 + 2 ───────────────────────────────────
          //
          // A kind carrying `'Msg`-producing handlers. `Tabs` stands in for the
          // phase's named targets because the real `Button.onClick` turns out NOT
          // to be a closure at all — it is an `Action` union, and the `'Msg` in
          // `Action.Dispatch of 'Msg` is a wire-OMITTED value rather than a
          // `"<closure>"` sentinel. That is a distinct case (see D2 open question
          // 2); `Tabs.onSelect` / `onCommit` are genuine closures, and two of them
          // with different argument types is what the spike needs to prove.
          //
          // Both slots are `TList TNode`-adjacent on purpose: `children` forces the
          // `'Msg` to travel Node → NodeKind → TabsSpec → Node again, which is the
          // recursion that would break a naive threading.
          { Tag = "Tabs"
            Category = "Layout"
            Annotations = Annotations.Empty
            Fields =
              [ { Name = "children"
                  Type = TList TNode
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                // Declared in Ordinal key order — the TS backend emits in author
                // order and does not sort, so `onCommit` precedes `onSelect` here.
                //
                // Required: always on the wire as the sentinel. A second argument
                // type, so the emission cannot be accidentally monomorphic.
                //
                // Revision 113 — annotated for the same two reasons the `Binding.Computed`
                // case is: it is true (the handler is written as a sentinel and read
                // back as a placeholder, so the function itself never crosses the wire),
                // and compiling `Generated.fs` is what proves the emitted attribute is
                // valid F# in the OTHER placement the emitter uses — its own line above
                // a record field, inside the generated spec record.
                { Name = "onCommit"
                  Type =
                    TFn
                        { FSharp = "string -> 'Msg"
                          TypeScript = "(tag: string) => Msg"
                          Placeholder = "(fun (_: string) -> box \"<closure>\")" }
                  Opt = Required
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations =
                    { Annotations.Empty with
                        InProcessOnly = true } }
                // Optional: PRESENCE is wire-visible, so decode must restore
                // `Some placeholder` — not `None`, and not `Some ()`.
                { Name = "onSelect"
                  Type =
                    TFn
                        { FSharp = "int -> 'Msg"
                          TypeScript = "(index: number) => Msg"
                          Placeholder = "(fun (_: int) -> box \"<closure>\")" }
                  Opt = Optional
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty } ] } ]
      // The node envelope's semantic style (the corpus's `SemanticStyle`), as far as the
      // vendored fixtures carry it: a badge's, a button's and a metric's tone and appearance.
      Records =
        [ { Name = "SemanticStyle"
            Params = []
            Fields =
              [ { Name = "appearance"
                  Type = TEnum "Appearance"
                  Opt = OmitDefault(VEnum "Auto")
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty }
                { Name = "tone"
                  Type = TEnum "ToneVariant"
                  Opt = OmitDefault(VEnum "Default")
                  Aliases = []
                  Keyed = false
                  Presence = None
                  Annotations = Annotations.Empty } ]
            Annotations = Annotations.Empty
            Inline = false } ]
      Defaults =
        [ { Kind = "Heading"
            Field = "variant"
            Value = VEnum "Standard" } ]
      // The mini IDL models a node envelope from the 0.49.0 corpus pin on: one optional
      // member, `style`, where the corpus carries a node's tone and appearance. A vocabulary
      // with no envelope is held elsewhere (the second-domain and score vocabularies).
      NodeFields =
        [ { Name = "style"
            Type = TRecord("SemanticStyle", [])
            Opt = Optional
            Aliases = []
            Keyed = false
            Presence = None
            Annotations = Annotations.Empty } ]
      Ops = []
      Wire = WireShape.Default
      // Revision 180 — this used to read `HardenPolicy.Default`, which handed the mini
      // IDL five tokens it never named and which happened to be right for two of
      // them. What it genuinely declares is ONE transparent case: `TextSource.Literal`
      // encodes bare, which is wire-visible and which `Generated.fs` and the
      // certification suite both depend on. It declares no GATED kind, because it has
      // none — there is no `Custom` here — and so nothing in this spike calls the
      // hardener; `Trust.harden` would refuse this vocabulary by name, which is the
      // honest answer rather than a floor gating a tag no node carries.
      Harden =
        { HardenPolicy.Undeclared with
            TransparentUnions = [ "TextSource", "Literal" ] } }

/// `TextSource.Literal` — the most-used value-union, sugared.
let lit (s: string) : IdlValue = VUnion("Literal", [ "text", VStr s ])

let private heading1 =
    VNode(
        "heading-1",
        "Heading",
        [ "level", VInt 2
          "text", lit "Channel performance"
          "variant", VEnum "Standard" ]
    )

/// A node's `style` envelope member, holding the members the fixture sets.
let private style (members: (string * IdlValue) list) : (string * IdlValue) list = [ "style", VRecord members ]

let private badge1 =
    VNodeEnv("badge-1", style [ "tone", VEnum "Info" ], "Badge", [ "label", lit "Beta" ])

let private btn1 =
    VNodeEnv(
        "btn-1",
        style [ "appearance", VEnum "Solid"; "tone", VEnum "Brand" ],
        "Button",
        [ "disabled", VUnion("State", [ "defaultValue", VBool false; "key", VStr "loading" ]) // Binding<bool>
          "icon", VStr "refresh"
          "label", lit "Refresh"
          "onClick", VUnion("Chain", [ "ops", VList [] ]) ]
    )

/// Metric — also reused as a child of Card and Stack (so the nested nodes are the same value).
let private metric1 =
    VNodeEnv(
        "metric-1",
        style [ "tone", VEnum "Brand" ],
        "Metric",
        [ "emphasis", VEnum "Normal"
          "format", VUnion("Currency", [ "code", VStr "GBP" ])
          "icon", VStr "trending-up"
          "label", lit "Revenue"
          "value", VUnion("Static", [ "value", VFloat 1234.5 ]) // Binding<float>
          "subtext", lit "vs last month"
          "trend", VUnion("Static", [ "value", VFloat 0.07 ]) // Binding<float>
          "trendFormat", VUnion("Percent", [ "decimals", VInt 1 ])
          "weight", VEnum "Standard" ]
    )

let private markdown1 =
    VNode("markdown-1", "Markdown", [ "text", lit "Updated hourly." ])

let private flexV =
    VUnion("Flex", [ "direction", VEnum "Vertical"; "wrap", VBool false ])

let private card1 =
    VNode(
        "card-1",
        "Box",
        [ "children", VList [ metric1 ]
          "heading", lit "Insights"
          "layout", flexV
          "role", VEnum "Section" ]
    )

let private stack1 =
    VNode(
        "stack-1",
        "Box",
        [ "children", VList [ metric1; markdown1 ]
          "layout", flexV
          "role", VEnum "Group" ]
    )

/// Fixture name → authored value. Each must encode byte-identical to `nodes/<name>.json`.
let cases: (string * IdlValue) list =
    [ "heading-1", heading1
      "badge-1", badge1
      "btn-1", btn1
      "metric-1", metric1
      "card-1", card1
      "markdown-1", markdown1
      "stack-1", stack1 ]

/// A negative control: one mutated field, asserted *not* to match its fixture — so a
/// green run is meaningful rather than vacuous.
let negativeControl: string * IdlValue =
    "heading-1",
    VNode(
        "heading-1",
        "Heading",
        [ "level", VInt 2
          "text", lit "Channel performance — TYPO"
          "variant", VEnum "Standard" ]
    )

/// A Button whose `disabled : Binding<bool>` is given a `float` value — must be rejected,
/// proving the generic instantiation type-checks (`'T` bound to `bool`, a `VFloat` does not
/// match). The rest of the node is well-formed so the failure is the element type alone.
let wrongElementType: IdlValue =
    VNode(
        "bad-binding",
        "Button",
        [ "disabled", VUnion("Static", [ "value", VFloat 1.0 ]) // Binding<bool> given a float
          "label", lit "x"
          "onClick", VUnion("Chain", [ "ops", VList [] ]) ]
    )
