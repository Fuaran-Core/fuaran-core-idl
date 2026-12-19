namespace Fuaran.Core.Idl

open Fuaran.Core

/// A name a type reference asked the vocabulary to resolve and the vocabulary does not declare
/// (Revision 513). Kept apart from a resolved form because every reader answers it differently: the
/// encoder and decoder refuse it only where the value is of the right shape, the sampler refuses it
/// outright, the validator names it, and the depth floor still reads a union reference's arguments.
[<RequireQualifiedAccess>]
type internal Undeclared =
    /// `TEnum name`.
    | Enum of name: string
    /// `TUnion(name, args)` — the arguments are kept because the depth floor and the validator read
    /// them whether or not the union resolves.
    | Union of name: string * args: IdlType list
    /// `TRecord(name, args)` — the arguments are kept because the validator reads them whether or not
    /// the record resolves.
    | Record of name: string * args: IdlType list

/// A union reference resolved against the vocabulary (Revision 513): the declaration, the binding its
/// arguments make, and the case the vocabulary declares transparent. The three facts the encoder,
/// the decoder, the sampler and the validator each used to look up for themselves.
type internal UnionForm =
    {
        /// The union's declared name.
        Name: string
        /// The type arguments the reference applies it to.
        Args: IdlType list
        /// The declaration.
        Decl: IdlUnion
        /// Each parameter bound by name to its argument ([[TypeParams.bind]]), or `None` when the
        /// reference applies the union to the wrong number of arguments. Each reader decides where
        /// in its own refusal order that fault is reported; the lowering only states it.
        Binding: Map<string, IdlType> option
        /// The tag of the case [[HardenPolicy.TransparentUnions]] declares transparent for this
        /// union — written BARE, its one field's value without a tag — or `None`.
        Transparent: string option
    }

/// A record reference resolved against the vocabulary (Revision 732): the declaration and the binding
/// its arguments make, as [[UnionForm]] states a union reference's.
type internal RecordForm =
    {
        /// The record's declared name.
        Name: string
        /// The type arguments the reference applies it to.
        Args: IdlType list
        /// The declaration, its fields as declared: a field naming a parameter still names it.
        Decl: IdlRecord
        /// Each parameter bound by name to its argument ([[TypeParams.bindRecord]]), or `None` when
        /// the reference applies the record to the wrong number of arguments.
        Binding: Map<string, IdlType> option
    }

/// **The IDL's lowered wire form (Revision 513, DECISIONS.md D179)** — what a value of one declared
/// [[IdlType]] looks like on the wire, decided once. [[Encode]], [[Decode]], [[Sample]] and
/// [[Declare]] switch on this rather than on the declared type, so the questions each of them used to
/// answer for itself are answered here and nowhere else: which declaration a name resolves to, how a
/// union's arguments bind and which of its cases is transparent, that a closure and a host-signature
/// function are one sentinel on the wire, that a hosted slot is its declared wire form or verbatim
/// JSON, and that an unbound type variable has no wire form.
///
/// **One level, not a tree.** The lowering is the type's HEAD: the item type of a list, a map's value
/// type, a hosted slot's declared wire type and a record's or union case's field types stay declared
/// [[IdlType]]s, lowered when a reader reaches them. A vocabulary is recursive (a node holds nodes, a
/// union names itself), so a fully lowered tree would not be finite, and lowering a child only when the
/// walk reaches it keeps every reader's refusal order exactly as it was: a fault in a slot the value
/// never reaches is still not reported.
///
/// **What it is not.** A declaration's spelling — `idl.json`'s type objects, the generated host
/// declarations — keeps the distinctions the wire erases (a `closure` is not a `fn`, a union is named
/// and applied rather than substituted), so the artifact writes the declared type and reads only the
/// sentinel spellings from here. Field PRESENCE stays [[Optionality]], read where each reader walks a
/// field list.
///
/// Internal: the code generator reads it through this package's existing `InternalsVisibleTo`, from
/// `NoInlining` functions (D129), when its emitters adopt it in their own phase.
[<RequireQualifiedAccess>]
type internal WireForm =
    /// A JSON string (`TStr`).
    | Str
    /// A JSON integer in the 32-bit range (`TInt`).
    | Int
    /// A JSON `true` / `false` (`TBool`).
    | Bool
    /// A JSON number, or WIRE_FORMAT §7's quoted non-finite token (`TFloat`).
    | Float
    /// A bare string from the enum's closed set of wire strings (`TEnum`, resolved).
    | Enum of IdlEnum
    /// The fixed string `wire`, standing for the one authored value `value` (`TClosure` and `TFn` →
    /// `"<closure>"` / `VClosure`; `TOpaque` → `"<opaque>"` / `VOpaque`).
    | Sentinel of value: IdlValue * wire: string
    /// Any JSON, carried verbatim (`TJson`, and a hosted slot that declares no wire form).
    | Verbatim
    /// A hosted slot that declares its wire form: the type it writes, and a string format on top.
    /// At least one of the two is `Some`; a slot declaring neither is [[Verbatim]].
    | Hosted of wire: IdlType option * format: HostedFormat option
    /// A `$type`-tagged object of a resolved union, or its transparent case written bare (`TUnion`).
    | Union of UnionForm
    /// An untagged object of a resolved record's fields (`TRecord`).
    | Record of RecordForm
    /// A JSON array of the item type (`TList`).
    | List of item: IdlType
    /// A JSON object whose authored keys map to the value type (`TMap`).
    | Map of value: IdlType
    /// A node, laid out as the vocabulary's node envelope declares (`TNode`).
    | Node
    /// A bare kind body, tagged against the vocabulary's kinds (`TKind`).
    | Kind
    /// A tree op, tagged against the vocabulary's ops (`TOp`).
    | Op
    /// A JSON string holding the one canonical spelling of a string-borne scalar of the wider data
    /// universe (Revision 639: `TInt64`, `TDecimal`, `TBytes`, `TTimeOfDay`, `TDuration`).
    | Text of TextScalar
    /// A JSON array of exactly one value per component, in order (`TTuple`).
    | Tuple of components: IdlType list
    /// A JSON array of distinct elements in canonical order (`TSet`).
    | Set of element: IdlType
    /// A JSON array of `[key, value]` pairs, keys distinct and in canonical order (`TKeyedMap`).
    | KeyedMap of key: IdlType * value: IdlType
    /// A type variable no instantiation bound (`TVar`): it has no wire form.
    | Unbound of name: string
    /// A reference to a name the vocabulary does not declare.
    | Undeclared of Undeclared

/// What a presence-keyed union's reading picks from an object's members (Revision 474) — see
/// [[UnionDiscrimination.ByPresence]].
[<RequireQualifiedAccess>]
type internal KeyedPick =
    /// No case's key is present.
    | NoCase
    /// One case is left once synthesised keys are explained.
    | Picked of IdlUnionCase * KeyedCase
    /// Two cases are left — the both-present refusal, at the SECOND one's key.
    | BothPresent of first: string * second: string

/// The lowering and the questions answered over it.
[<RequireQualifiedAccess>]
module internal WireForm =

    /// The sentinel a function-typed slot (`TClosure`, `TFn`) is written as.
    [<Literal>]
    let closure = "<closure>"

    /// The sentinel an erased `obj` slot (`TOpaque`) is written as.
    [<Literal>]
    let opaque = "<opaque>"

    /// The lowered form of `t` in `idl`: its head resolved against the vocabulary's declarations and
    /// policy, its children left declared (see [[WireForm]]).
    let ofType (idl: Idl) (t: IdlType) : WireForm =
        match t with
        | TStr -> WireForm.Str
        | TInt -> WireForm.Int
        | TBool -> WireForm.Bool
        | TFloat -> WireForm.Float
        | TEnum name ->
            match IdlLookup.tryEnum idl name with
            | Some e -> WireForm.Enum e
            | None -> WireForm.Undeclared(Undeclared.Enum name)
        | TUnion(name, args) ->
            match IdlLookup.tryUnion idl name with
            | Some u ->
                WireForm.Union
                    { Name = name
                      Args = args
                      Decl = u
                      Binding = TypeParams.bind u args
                      Transparent = TransparentUnion.tag idl.Harden u }
            | None -> WireForm.Undeclared(Undeclared.Union(name, args))
        | TVar v -> WireForm.Unbound v
        | TNode -> WireForm.Node
        | TList inner -> WireForm.List inner
        | TClosure
        | TFn _ -> WireForm.Sentinel(VClosure, closure)
        | TOpaque -> WireForm.Sentinel(VOpaque, opaque)
        | TJson
        | THosted { Wire = None; Format = None } -> WireForm.Verbatim
        | THosted h -> WireForm.Hosted(h.Wire, h.Format)
        | TRecord(name, args) ->
            match IdlLookup.tryRecord idl name with
            | Some r ->
                WireForm.Record
                    { Name = name
                      Args = args
                      Decl = r
                      Binding = TypeParams.bindRecord r args }
            | None -> WireForm.Undeclared(Undeclared.Record(name, args))
        | TMap valueType -> WireForm.Map valueType
        | TKind -> WireForm.Kind
        | TOp -> WireForm.Op
        | TInt64 -> WireForm.Text TextScalar.Int64
        | TDecimal -> WireForm.Text TextScalar.Decimal
        | TBytes -> WireForm.Text TextScalar.Bytes
        | TTimeOfDay -> WireForm.Text TextScalar.TimeOfDay
        | TDuration -> WireForm.Text TextScalar.Duration
        | TTuple components -> WireForm.Tuple components
        | TSet element -> WireForm.Set element
        | TKeyedMap(key, value) -> WireForm.KeyedMap(key, value)

    /// **Whether `t` is ORDERABLE (Revision 639, DECISIONS.md D251)** — admitted as a set's element or
    /// a keyed map's key. An orderable type's canonical JSON text is a function of its value with an
    /// inverse (each value has exactly one spelling, and the decoder reads it back), so comparing the
    /// texts ([[ScalarText.compare]]) is a strict total order on its values. A string, a 32-bit or
    /// 64-bit integer, a boolean, a declared enum, a decimal, bytes, a time of day, a duration, and a
    /// tuple of orderable types. A float is not: `NaN` equals nothing, itself included. An object is
    /// not: its text depends on a key order the vocabulary chooses.
    let rec orderable (idl: Idl) (t: IdlType) : bool =
        match ofType idl t with
        | WireForm.Str
        | WireForm.Int
        | WireForm.Bool
        | WireForm.Enum _
        | WireForm.Text _ -> true
        | WireForm.Tuple components -> components |> List.forall (orderable idl)
        | _ -> false

    /// A declaration's fields at an instantiation: each field's type with the binding's arguments
    /// substituted for the declaration's parameters.
    let private fieldsAt (binding: Map<string, IdlType>) (fields: IdlField list) : IdlField list =
        fields
        |> List.map (fun f ->
            { f with
                Type = TypeParams.substitute binding f.Type })

    /// A union case's fields at an instantiation ([[UnionForm.Binding]]).
    let caseFields (binding: Map<string, IdlType>) (c: IdlUnionCase) : IdlField list = fieldsAt binding c.Fields

    /// A record's fields at an instantiation ([[RecordForm.Binding]]), as [[caseFields]] answers a
    /// union case's (Revision 732).
    let recordFields (binding: Map<string, IdlType>) (r: IdlRecord) : IdlField list = fieldsAt binding r.Fields

    /// The JSON kind a value of the form takes — a `WrongKind` refusal's `Expected`.
    let jsonKind (form: WireForm) : string =
        match form with
        | WireForm.Str
        | WireForm.Enum _
        | WireForm.Undeclared(Undeclared.Enum _)
        | WireForm.Sentinel _
        | WireForm.Text _ -> "string"
        | WireForm.Int -> "int"
        | WireForm.Bool -> "bool"
        | WireForm.Float -> "number"
        | WireForm.List _
        | WireForm.Tuple _
        | WireForm.Set _
        | WireForm.KeyedMap _ -> "array"
        | WireForm.Record _
        | WireForm.Map _
        | WireForm.Node
        | WireForm.Kind
        | WireForm.Op
        | WireForm.Union _
        | WireForm.Undeclared(Undeclared.Union _ | Undeclared.Record _) -> "object"
        | WireForm.Verbatim
        | WireForm.Hosted _
        | WireForm.Unbound _ -> "any value"

    /// Whether a value of `t` can encode to a JSON OBJECT — the shape a transparent case must not
    /// have (Revision 292 amendment): the case goes out bare, and a bare object is what every other case
    /// looks like, so the hosts would disagree on which case it is. A reference the vocabulary does
    /// not declare answers by its shape, so the rule holds before the reference is resolved.
    let rec objectCapable (idl: Idl) (t: IdlType) : bool =
        match ofType idl t with
        | WireForm.Verbatim
        | WireForm.Record _
        | WireForm.Map _
        | WireForm.Union _
        | WireForm.Node
        | WireForm.Kind
        | WireForm.Op
        | WireForm.Hosted(None, _)
        | WireForm.Undeclared(Undeclared.Union _ | Undeclared.Record _) -> true
        | WireForm.Hosted(Some w, _) -> objectCapable idl w
        | WireForm.Str
        | WireForm.Int
        | WireForm.Bool
        | WireForm.Float
        | WireForm.Enum _
        | WireForm.Undeclared(Undeclared.Enum _)
        | WireForm.Sentinel _
        | WireForm.List _
        | WireForm.Text _
        | WireForm.Tuple _
        | WireForm.Set _
        | WireForm.KeyedMap _
        | WireForm.Unbound _ -> false

    /// **The sampler's depth floor, read off the lowering** — whether sampling a value of `t` AT the
    /// floor can still reach a node (ref-698; here since Revision 513, so the predicate and the draw
    /// switch on one form). At the floor [[Sample]] draws a list or map EMPTY, a union from its nullary
    /// cases when it has any, and an optional field absent; so a node, a bare kind and an op reach
    /// (none has a floor arm of its own), a record reaches through a required field that does, a union
    /// through a required field of a case the floor may draw, and nothing else reaches.
    ///
    /// Why the floor exists at all: a bare node had no floor arm, so a vocabulary that reaches a node
    /// from a node by any non-list path (a kind's required child, the node envelope's optional state
    /// behaviour holding nodes) recursed until the stack went once the sampler drew envelopes.
    ///
    /// A union also reaches when one of its type ARGUMENTS does, whether or not a case the floor draws
    /// holds it, and its cases' fields are read as declared (an unbound variable reaches nothing). That
    /// is wider than the draw in exactly one corner — an argument that reaches a node only behind a
    /// case the floor never draws — and it is kept: an answer that moves here moves which draws the
    /// sampler takes, and so every seeded stream over a vocabulary with that shape. A record reads its
    /// arguments and its declared fields the same way (Revision 732), wider where an argument reaches a
    /// node only behind an optional member.
    ///
    /// `seen` breaks declaration cycles, so it guards a declaration's FIELDS and nothing else. An
    /// argument is a smaller type than the reference it is written in, so it is read under the `seen`
    /// the reference was reached with, whether or not the declaration was entered already:
    /// `Box<Box<node>>` reaches a node through the inner `Box`, and a case holding `Alt<node>` inside
    /// `Alt` reaches one through that argument. Neither is a cycle.
    let rec reachesNodeAtFloor (idl: Idl) (seen: Set<string>) (t: IdlType) : bool =
        let byArgs (args: IdlType list) =
            args |> List.exists (reachesNodeAtFloor idl seen)

        match ofType idl t with
        | WireForm.Node
        | WireForm.Kind
        | WireForm.Op -> true
        | WireForm.Record r ->
            byArgs r.Args
            || (not (Set.contains ("r:" + r.Name) seen)
                && requiredReachesNode idl (Set.add ("r:" + r.Name) seen) r.Decl.Fields)
        | WireForm.Union u ->
            // The floor prefers a nullary case when the union has one, and a nullary case has no
            // fields — so only a union WITHOUT one can still reach a node through a case.
            let candidates =
                match u.Decl.Cases |> List.filter (fun c -> List.isEmpty c.Fields) with
                | [] -> u.Decl.Cases
                | nullary -> nullary

            byArgs u.Args
            || (not (Set.contains ("u:" + u.Name) seen)
                && candidates
                   |> List.exists (fun c -> requiredReachesNode idl (Set.add ("u:" + u.Name) seen) c.Fields))
        | WireForm.Undeclared(Undeclared.Union(_, args) | Undeclared.Record(_, args)) -> byArgs args
        // Revision 639 — a tuple draws every component, so it reaches what any of them reaches; a set and
        // a keyed map are drawn empty at the floor, as a list and a map are.
        | WireForm.Tuple components -> byArgs components
        | _ -> false

    /// Whether a REQUIRED one of `fields` reaches a node at the depth floor — the fields an owner
    /// cannot leave out there ([[reachesNodeAtFloor]]). An owner (a kind, an op) for which this is
    /// false is a leaf the floor may draw.
    and requiredReachesNode (idl: Idl) (seen: Set<string>) (fields: IdlField list) : bool =
        fields
        |> List.exists (fun f -> f.Opt = Required && reachesNodeAtFloor idl seen f.Type)

    // -----------------------------------------------------------------------
    // Revision 539 (DECISIONS.md D190) — the MEMBER-level questions: under which spellings a member is
    // read, and whether a conditionally-present member is meaningful. Answered once, here, so the
    // encoder, the decoder and the sampler cannot disagree about either; the generated F# decoder
    // renders the same reading over the raw object.
    // -----------------------------------------------------------------------

    /// The spellings a member is read under, in priority order: its canonical name, then its aliases.
    let spellings (f: IdlField) : string list = f.Name :: f.Aliases

    /// The member `f` in a wire object, read under its [[spellings]]: the spelling found and its value.
    /// The canonical spelling wins when it is present; otherwise the first alias present is the member.
    let memberAt (f: IdlField) (members: (string * JVal) list) : (string * JVal) option =
        spellings f
        |> List.tryPick (fun n -> members |> List.tryPick (fun (k, v) -> if k = n then Some(n, v) else None))

    /// The wire values that decode to the scalar `v` at `t` — the canonical encoding, and for an enum
    /// spelling every alias of its case as well. Empty for a value that is not a scalar (a presence
    /// condition compares only scalars; [[Declare.errors]] refuses any other).
    let scalarSpellings (idl: Idl) (t: IdlType) (v: IdlValue) : JVal list =
        match ofType idl t, v with
        | WireForm.Str, VStr s -> [ JStr s ]
        | WireForm.Int, VInt i -> [ JInt i ]
        | WireForm.Bool, VBool b -> [ JBool b ]
        | WireForm.Enum e, VEnum w ->
            match e.CaseAccepting w with
            | Some case -> JStr(e.WireOf case) :: (e.AliasesOf case |> List.map JStr)
            | None -> []
        | _ -> []

    let private fieldNamed (fields: IdlField list) (name: string) : IdlField option =
        fields |> List.tryFind (fun f -> f.Name = name)

    /// Whether a presence condition of the member `self` holds over a WIRE object's members (the
    /// decoder's question). The sibling is read under its spellings; an `OmitDefault` sibling the object
    /// does not carry holds its default. Revision 660 — [[WhenNonEmpty]] reads `self` and fails only on an
    /// explicit EMPTY array, so a member of the wrong kind still reaches its decoder and is refused there.
    let holdsOnWire
        (idl: Idl)
        (fields: IdlField list)
        (self: IdlField)
        (c: PresenceCondition)
        (members: (string * JVal) list)
        : bool =
        let held (name: string) =
            fieldNamed fields name
            |> Option.bind (fun f -> memberAt f members |> Option.map (fun (_, j) -> f, j))

        match c with
        | WhenPresent s -> (held s).IsSome
        | WhenAbsent s -> (held s).IsNone
        | WhenEquals(s, v) ->
            match held s, fieldNamed fields s with
            | Some(f, j), _ -> scalarSpellings idl f.Type v |> List.contains j
            | None, Some { Opt = OmitDefault d } -> d = v
            | None, _ -> false
        | WhenNonEmpty ->
            match memberAt self members with
            | Some(_, JArr []) -> false
            | _ -> true

    /// Whether a presence condition of the member named `self` holds over AUTHORED members (the
    /// encoder's and the sampler's question): an absent or `VAbsent` `OmitDefault` sibling holds its
    /// default. Revision 660 — [[WhenNonEmpty]] holds when `self` holds a non-empty list.
    let holdsAuthored
        (fields: IdlField list)
        (self: string)
        (c: PresenceCondition)
        (authored: (string * IdlValue) list)
        : bool =
        let held (name: string) =
            match authored |> List.tryFind (fun (n, _) -> n = name) with
            | Some(_, v) when v <> VAbsent -> Some v
            | _ ->
                match fieldNamed fields name with
                | Some { Opt = OmitDefault d } -> Some d
                | _ -> None

        match c with
        | WhenPresent s -> (held s).IsSome
        | WhenAbsent s -> (held s).IsNone
        | WhenEquals(s, v) -> held s = Some v
        | WhenNonEmpty ->
            match held self with
            | Some(VList(_ :: _)) -> true
            | _ -> false

    // -----------------------------------------------------------------------
    // Revision 550 (DECISIONS.md D198) — the STRICT-MEMBERS policy's data: the members an object of a
    // declared shape may carry, derived from the declaration and nowhere else. A strict reading
    // refuses any other member `UndeclaredMember` at it (`Decoder.members`); a lenient reading (every
    // reader without the word strict in its name) reads past it.
    // -----------------------------------------------------------------------

    /// The member `f` as the DECODER reads it from a wire object: under its [[spellings]], and absent when its presence condition fails — so a
    /// meaningless member decodes as its optionality's absence, exactly as if the document had not
    /// carried it. Revision 723 (DECISIONS.md D288) — with the spelling it was read under, which is where
    /// a refusal inside it is located: the document as written.
    let readMember
        (idl: Idl)
        (fields: IdlField list)
        (f: IdlField)
        (members: (string * JVal) list)
        : (string * JVal) option =
        match f.Presence with
        | Some c when not (holdsOnWire idl fields f c members) -> None
        | _ -> memberAt f members

    // -----------------------------------------------------------------------
    // Revision 474 (DECISIONS.md D220) — the INLINE declarations: an inline record and a presence-keyed
    // union put their members on the object that holds them. Answered here once, so the encoder, the
    // decoder, the sampler and the generated hosts lay them out and read them alike.
    // -----------------------------------------------------------------------

    /// The inline record `t` names, when it names one: the REFERENCE resolved, so a reader has the
    /// binding the reference's arguments make beside the declaration (Revision 732). An inline record's
    /// members sit on the object holding it, and what a member naming a parameter holds is the
    /// holder's to say: a parameterised case that holds one passes its own argument down.
    let inlineRecord (idl: Idl) (t: IdlType) : RecordForm option =
        match ofType idl t with
        | WireForm.Record r when r.Decl.Inline -> Some r
        | _ -> None

    /// A resolved record reference's fields at its instantiation ([[recordFields]]), for a question
    /// about the members the record puts on an object. A reference applying the wrong number of
    /// arguments answers the fields as declared: no binding moves a member's NAME, and the reader of
    /// the record's VALUE is where that fault is refused.
    let instantiatedFields (r: RecordForm) : IdlField list =
        match r.Binding with
        | Some binding -> recordFields binding r.Decl
        | None -> r.Decl.Fields

    /// The presence-keyed union `t` names, with its rules, when it names one.
    let keyedUnion (idl: Idl) (t: IdlType) : (IdlUnion * KeyedCase list) option =
        match ofType idl t with
        | WireForm.Union { Decl = u } ->
            match u.Discrimination with
            | UnionDiscrimination.ByPresence keyed -> Some(u, keyed)
            | UnionDiscrimination.Tagged -> None
        | _ -> None

    /// Whether `t` is an inline declaration — an inline record or a presence-keyed union.
    let isInline (idl: Idl) (t: IdlType) : bool =
        (inlineRecord idl t).IsSome || (keyedUnion idl t).IsSome

    /// A presence-keyed union's ROSTER: every member any case writes, each at its first appearance
    /// across the cases in declaration order — the order the encoder writes a case's members in.
    let keyedRoster (u: IdlUnion) : string list =
        u.Cases
        |> List.collect (fun c -> c.Fields |> List.filter (fun f -> f.Opt <> HostOnly))
        |> List.map _.Name
        |> List.distinct

    /// The case a presence-keyed union's reading picks from an object's members: the cases whose key
    /// is present, less those whose key another such case synthesises.
    let pickKeyed (u: IdlUnion) (keyed: KeyedCase list) (members: (string * JVal) list) : KeyedPick =
        let has (k: string) =
            members |> List.exists (fun (n, _) -> n = k)

        let present = keyed |> List.filter (fun k -> has k.Key)

        let explained (k: KeyedCase) =
            present
            |> List.exists (fun o -> o.Case <> k.Case && o.Synthesised |> List.exists (fun (n, _) -> n = k.Key))

        match present |> List.filter (explained >> not) with
        | [] -> KeyedPick.NoCase
        | [ k ] ->
            match u.Cases |> List.tryFind (fun c -> c.Tag = k.Case) with
            | Some c -> KeyedPick.Picked(c, k)
            | None -> KeyedPick.NoCase
        | a :: b :: _ -> KeyedPick.BothPresent(a.Key, b.Key)

    /// Revision 745 (DECISIONS.md D220.3) — the declared field a presence-keyed case's SYNTHESISED member
    /// is read at: the member of that name another case declares. `None` for a name no case declares,
    /// which the declaration check refuses.
    let synthesisedField (u: IdlUnion) (name: string) : IdlField option =
        u.Cases
        |> List.tryPick (fun c -> c.Fields |> List.tryFind (fun f -> f.Name = name))

    /// The members an object holding `fields` may carry under a strict reading: `extra` (the
    /// discriminator, a node's `id` and kind key — what the layout itself puts there), then every
    /// spelling of every field that is on the wire. A host-only field is never on the wire, so its
    /// name is undeclared there; a member whose presence condition fails is still declared.
    ///
    /// Revision 474 — an inline record's members and a presence-keyed union's ([[keyedRoster]]) are the
    /// holding object's, so they are on its roster where the field is declared.
    let rec roster (idl: Idl) (extra: string list) (fields: IdlField list) : string list =
        extra
        @ (fields
           |> List.filter (fun f -> f.Opt <> HostOnly)
           |> List.collect (fun f ->
               match inlineRecord idl f.Type, keyedUnion idl f.Type with
               | Some r, _ -> roster idl [] (instantiatedFields r)
               | _, Some(u, _) -> keyedRoster u
               | None, None -> spellings f))
