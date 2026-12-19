namespace Fuaran.Core.Idl.Emit

open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types
open Fuaran.Core.Idl.Emit.Core

/// Revision 511 — where a kind's object sits in the node envelope: under one key of the envelope
/// object (`{ "id", "kind": { … } }`), or merged into it (`{ "$type", "id", …kind members }`).
/// Decided once at resolution from the vocabulary's declared envelope shape; the printers read
/// this rather than each matching the shape.
[<RequireQualifiedAccess>]
type internal KindPlacement =
    /// The kind object is the value of the named envelope key.
    | NestedUnder of key: string
    /// The kind's discriminator and members are the envelope object's own keys.
    | Merged

/// Revision 511 — the node envelope's object layout: where the kind sits and the envelope's own
/// declared members (`idl.NodeFields`, in declared order).
type internal EnvelopeLayout =
    { Kind: KindPlacement
      Members: IdlField list }

/// Revision 511 — how one union case is laid out on the wire: discriminator-tagged (the default),
/// or BARE — its single field's value with no envelope (a declared transparent case). A declared
/// transparent case that does not carry exactly one field has no bare layout; the refusal is
/// carried, not raised, so a backend that never prints the case (the JSON schema's `oneOf`
/// lists the fields it has) is not refused by a printer that would.
[<RequireQualifiedAccess>]
type internal CaseLayout =
    | Tagged
    | Bare of Result<IdlField, CodegenError>

/// Revision 732 — an inline record as the field holding it REFERS to it: the declaration, the type
/// arguments the reference applies, and the members it lays on the holding object at that
/// instantiation. A member naming one of the record's parameters is here at the argument, so a
/// backend that reads [[Fields]] lays out and reads the instantiation without binding anything
/// itself; a holder that passes its own parameter down leaves that variable in [[Args]] and in the
/// member types, for the holder's own instantiation to bind.
type internal InlineRecord =
    {
        /// The declaration: its name and annotations, its fields as declared.
        Decl: IdlRecord
        /// The type arguments the reference applies, in position.
        Args: IdlType list
        /// The members on the holding object, each at the reference's instantiation.
        Fields: IdlField list
    }

/// Revision 474 (DECISIONS.md D220) — an INLINE declaration a field holds: its members are keys of the
/// object holding the field, so no printer sees a nested key. An inline record is read and written
/// member by member from that object; a presence-keyed union's case is the one whose key is
/// present ([[UnionDiscrimination.ByPresence]]), its members and its synthesised members laid out
/// in the union's roster order.
[<RequireQualifiedAccess>]
type internal InlineSlot =
    | Record of InlineRecord
    | Keyed of IdlUnion * KeyedCase list

/// A generic declaration instantiated at the arguments a vocabulary names: its instance name
/// ([[Decl.instName]]), the declaration, and the parameter binding. `'Declaration` is an
/// `IdlUnion` or (Revision 732) an `IdlRecord`: one shape for both.
type internal Instantiation<'Declaration> =
    { Name: string
      Declaration: 'Declaration
      Subst: Map<string, IdlType> }

/// Revision 525 — what a kind selection reaches ON THE WIRE, monomorphised: the closed types (no
/// type variable left) a model of the wire declares or iterates, in FIRST-REACH order. The walk
/// starts at the node, takes the envelope's wire fields and then the selected kinds' in the
/// caller's order; a record or a union instance is placed when it is first met, before what it
/// reaches, and a list or a map after its element. A host-only field is never on the wire and
/// reaches nothing; a hosted slot reaches its DECLARED wire form (Revision 252), the value every
/// host's decoder checks, and nothing when it declares none. Two types that are one wire type
/// (a hosted slot and its declared wire, a `TFn` and a `TClosure`) are one entry.
///
/// Revision 732 — a record is an entry per INSTANTIATION, as a union is: `Ranged<float>` and
/// `Ranged<int>` are two, each reaching its fields at its own arguments. A vocabulary whose
/// instantiations are infinitely many (a declaration that reaches itself at a larger argument) has
/// no reach to walk: whether it has is decided from the declarations before the walk starts
/// (`Instantiations`), the walk is not made, and [[Unread]] says why. Every other reach is walked
/// to its end, however deep it nests.
///
/// This is the reach the F* model is printed from. The host reach above ([[Decl.Records]] and
/// its siblings) answers a different question — which declarations the host SOURCE must state,
/// including those named only by a signature or a host-only field — and is a set in declaration
/// order; this one is a sequence, because the model's order is the order it was reached in.
type internal WireReach =
    {
        /// `TNode`, then everything the node envelope reaches, in first-reach order.
        FromEnvelope: IdlType list
        /// Everything the selected kinds reach beyond [[FromEnvelope]], in first-reach order.
        FromKinds: IdlType list
        /// The enums met, in first-reach order.
        Enums: string list
        /// Why the reach was not walked, in the sentence every entry that must name each
        /// instantiation refuses in: the declaration that reaches itself at a larger argument, or
        /// that the instantiations are more than an enumeration reads. The three lists then hold
        /// the node alone. `None` for every other vocabulary, whose reach is complete.
        Unread: string option
    }

/// Revision 525 — an IDL-declared default VALUE as a typed literal: the value at the type it is
/// declared at, every admissibility question already answered. [[Decl.literal]] is the ONE place
/// a default is admitted or refused; each backend prints what it admits (the F# backend's
/// `fsDefaultLit`, the F* target's `defaultLit`), and a backend that cannot spell an admitted
/// literal says so as its own boundary, never by deciding admissibility again. A record's and a
/// union case's members stay as authored: the presence rules that read them are the printers'.
[<RequireQualifiedAccess>]
type internal Literal =
    | Str of string
    | Int of int
    /// A finite float — also an integer authored at a float slot.
    | Float of float
    | Bool of bool
    /// The enum's HOST case, resolved from the wire spelling the value carries.
    | Enum of enumName: string * case: string
    | EmptyList
    /// The EMPTY map (Revision 539) — admitted where the field's own type is the map, never nested in a
    /// record or union literal (see [[FSharpDefaults.fsDefaultLit]]).
    | EmptyMap
    /// A JSON value at a `TJson` slot (Revision 539) — every string well-formed and every number finite;
    /// admitted where the field's own type is the JSON slot, never nested.
    | Json of JVal
    | Record of IdlRecord * args: IdlType list * authored: (string * IdlValue) list
    | Union of IdlUnion * args: IdlType list * IdlUnionCase * authored: (string * IdlValue) list
    /// Revision 656 — a 64-bit integer (D251.3), read from its canonical decimal text.
    | Int64 of int64
    /// Revision 656 — a string-borne scalar every host binds to its canonical text: a decimal, a time
    /// of day or a duration (D251.4, D251.6). The type is carried for the target that refines the
    /// text by the type's grammar (the F* model).
    | Text of scalar: IdlType * text: string
    /// Revision 656 — bytes (D251.5): the canonical base64 text and the bytes it spells.
    | Bytes of text: string * bytes: byte[]
    /// Revision 656 — a tuple at its declared arity. Its items stay as authored, as a record's members
    /// do: each is admitted at its component type by the traversal that prints it.
    | Tuple of components: IdlType list * items: IdlValue list
    /// Revision 656 — the EMPTY set and the EMPTY keyed map, admitted where the member's own type is the
    /// collection and never nested, as the empty map is (Revision 539).
    | EmptySet
    | EmptyKeyedMap

/// Revision 524 (carried from 511.t4) — WHERE a member's value is asked for. The sites differ in
/// exactly two policies, and this is where they are stated, once: what a HOST-ONLY member takes,
/// and what a REQUIRED member with no value is.
[<RequireQualifiedAccess>]
type internal ValueSite =
    /// A member inside a declared default LITERAL (a record's or a union case's): the literal is
    /// used in pattern position too, so a host-only member (its placeholder is an expression) and
    /// a required member with no authored value are refused.
    | Literal
    /// A field of a smart constructor or a derived default record: a host-only member takes its
    /// placeholder, a required member with no declared default is the caller's PARAMETER, and an
    /// omit-default member takes its identity default whatever is declared beside it.
    | Constructor
    /// A field of a scaffolded authored VALUE: a host-only member takes its placeholder (a wire
    /// value at its name is not its value), and a required member with no value is refused.
    | Scaffold

/// Revision 524 (511.t4) — the value one member takes at a [[ValueSite]], decided by
/// [[Decl.memberValue]] and printed by each backend (F#, TypeScript, F*), so no backend restates
/// a presence policy.
[<RequireQualifiedAccess>]
type internal MemberValue =
    /// The member carries this value as it is (a required member's value, an omit-default
    /// member's authored value).
    | Carries of IdlValue
    /// An OPTIONAL member carrying this value (F# `Some(…)`; TypeScript the value).
    | Optional of IdlValue
    /// An omit-default member at its identity default.
    | IdentityDefault of IdlValue
    /// An optional member with no value (F# `None`; TypeScript the member is omitted).
    | Absent
    /// A host-only member: its `TFn` placeholder (absent from the TypeScript object).
    | Placeholder
    /// A required member with no value at a constructor: the caller passes it.
    | Parameter
    /// The site refuses the member, naming the value it was offered (`VAbsent` when none).
    | Refused of IdlValue

/// Revision 511 — THE ONE RESOLUTION of a vocabulary for one kind selection (B §8 S2). Built once
/// by [[Decl.resolve]] and handed to every emitter, which reads the declaration graph from here
/// and never re-walks the `Idl`: what a selection reaches, which declarations carry the message
/// parameter, which take wire equality, which hold a node, the generic instantiations, the
/// envelope layout. Each answer used to be computed by its own walk in the emitter that needed
/// it (seven walks and four helpers); two backends can no longer disagree about reach, because
/// there is one reach.
///
/// Orders are the orders the emitters always used, which the byte guards hold: the reached
/// enums, unions and records in DECLARATION order (the reach is a set, filtered over the
/// declarations), the selected kinds in the caller's order.
type internal Decl =
    {
        /// The vocabulary, for the printers' per-declaration reads (names, wire settings).
        Idl: Idl
        /// The selected kinds, in the order the caller named them.
        Kinds: IdlKind list
        /// The enums the selection (and the node envelope) reaches, in declaration order.
        Enums: IdlEnum list
        /// The unions the selection reaches, in declaration order.
        Unions: IdlUnion list
        /// The records the selection reaches, in declaration order.
        Records: IdlRecord list
        /// Kind tag → declared host projection (empty for a backend with no host projections:
        /// a projection is host source, so only the F# module declares one).
        Projections: Map<string, KindProjection>
        /// The type names emitted generic in `'Msg` (vocabulary-wide).
        Msg: Set<string>
        /// The declaration keys (`Node`, `R:<record>`, `S:<kind>`) that take wire equality.
        EqualityCapable: Set<string>
        /// The reached record / union names that hold a node at any depth.
        NodeHolders: Set<string>
        /// Whether any declaration earns an `Obsolete` attribute.
        Obsolete: bool
        /// Whether the vocabulary declares any hosted slot.
        Hosted: bool
        /// Whether any hosted slot declares a format.
        HostedFormat: bool
        /// The node envelope's layout.
        Envelope: EnvelopeLayout
        /// Revision 525 — what the selection reaches on the wire, monomorphised and in first-reach
        /// order (see [[WireReach]]).
        Wire: WireReach
    }

/// Revision 723 (DECISIONS.md D190.1, D190.2, D288) — the test a decoder applies, over the RAW object, before
/// it reads a member declaring a presence condition: each sibling read under its spellings, as
/// `WireForm.holdsOnWire` reads it. Stated once here, so the F# and the TypeScript decoders print one
/// reading rather than each restating the rule.
[<RequireQualifiedAccess>]
type internal PresenceReading =
    /// The member declares no condition: it is read whenever it is present.
    | Unconditional
    /// The sibling read under these spellings is present.
    | SiblingPresent of spellings: string list
    /// The sibling read under these spellings is absent.
    | SiblingAbsent of spellings: string list
    /// The sibling read under these spellings holds one of these wire values; `absentHolds` says whether
    /// its absence holds (an `OmitDefault` sibling whose default is the value compared).
    | SiblingEquals of spellings: string list * values: JVal list * absentHolds: bool
    /// The member itself, read under its own spellings, is anything but an explicit empty array.
    | SelfNonEmpty

/// Revision 723 — a member declaring an alias or a presence condition as a decoder reads it: the spellings it
/// is read under, the canonical one first, and the test it is read under.
type internal MemberReading =
    { Spellings: string list
      Presence: PresenceReading }

/// Revision 748 (DECISIONS.md D308) — what a self-recursive union's fold reads: the record instantiations it
/// enters that hold a value of the union on some path, each by its instance name ([[Decl.instName]]), and
/// each as the reference it is with the members that hold one, in the order first reached. The fold
/// walks each in a function of its own, so a recursive record is followed by recursion in the emitted
/// code and a record many paths reach is emitted once.
type internal FoldReach =
    { Holders: Set<string>
      Records: (IdlType * IdlField list) list }

[<RequireQualifiedAccess>]
module internal Decl =

    // -----------------------------------------------------------------------
    // Reach — the enums, unions and records a kind selection transitively references.
    // -----------------------------------------------------------------------

    /// Transitive closure of the enum / union / record types referenced from a set of kinds —
    /// through union case fields, record fields, list and set elements, map value-types, a keyed
    /// map's keys and values, tuple components, and union and record type-args. Records ↔ unions
    /// are mutually recursive (`CellKindErased.ButtonGroup` holds a `ButtonGroupItem` record;
    /// `FormField` holds a `FormFieldKind` union), so the walk visits both. Returns each set filtered to IDL declaration order.
    let private referenced (idl: Idl) (kinds: IdlKind list) : IdlEnum list * IdlUnion list * IdlRecord list =
        let enums = System.Collections.Generic.HashSet<string>()
        let unions = System.Collections.Generic.HashSet<string>()
        let records = System.Collections.Generic.HashSet<string>()

        // A worklist, not a recursion (Revision 750): a chain of records as long as a vocabulary declares is
        // walked without exhausting the stack. The sets are read in declaration order, so the order the
        // walk visits them in is not observable.
        let work = System.Collections.Generic.Stack<IdlType>()

        // ref-691 — a declared type NAMED IN A SIGNATURE is reachable. `TFn.FSharp` is free
        // text the walker cannot parse, so this searches it for the names the IDL already
        // declares: self-limiting (it can only mark something the IDL defines), and without it
        // a type reached ONLY through a signature (`Motion`) is never emitted.
        let visitNamed (text: string) =
            for e in idl.Enums do
                if text.Contains e.Name then
                    enums.Add e.Name |> ignore

            for r in idl.Records do
                if text.Contains r.Name then
                    work.Push(TRecord(r.Name, []))

            for u in idl.Unions do
                if text.Contains u.Name then
                    work.Push(TUnion(u.Name, []))

        let visit (t: IdlType) =
            match t with
            | TEnum n -> enums.Add n |> ignore
            | TUnion(n, args) ->
                args |> List.iter work.Push

                if unions.Add n then
                    match CodegenLookup.tryUnion idl n with
                    | Some u ->
                        for c in u.Cases do
                            for f in c.Fields do
                                work.Push f.Type
                    | None -> ()
            | TRecord(n, args) ->
                // Revision 732 — a declaration named only as a record's argument is reached.
                args |> List.iter work.Push

                if records.Add n then
                    match CodegenLookup.tryRecord idl n with
                    | Some r ->
                        for f in r.Fields do
                            work.Push f.Type
                    | None -> ()
            | TList inner
            | TSet inner
            | TMap inner -> work.Push inner
            // Revision 750 — a declaration named only inside a tuple or a keyed map is reached too.
            | TTuple components -> components |> List.iter work.Push
            | TKeyedMap(k, v) ->
                work.Push k
                work.Push v
            | TFn sg -> visitNamed sg.FSharp
            // A hosted slot's type and codec expressions may reference declared types AND
            // generated codecs (`encRangePair`) — a type reached only that way is still emitted.
            | THosted h ->
                // Revision 252 — a declared wire form is a reachability root like any field type.
                h.Wire |> Option.iter work.Push
                visitNamed (h.FSharp + " " + h.Encode + " " + h.Decode)
            | _ -> ()

        for k in kinds do
            for f in k.Fields do
                work.Push f.Type
        // ref-690 — the node envelope is a reachability ROOT too: its records are reachable
        // from no kind, so walking only the kinds emits a `Node` whose field types are undeclared.
        for f in idl.NodeFields do
            work.Push f.Type

        while work.Count > 0 do
            visit (work.Pop())

        idl.Enums |> List.filter (fun e -> enums.Contains e.Name),
        idl.Unions |> List.filter (fun u -> unions.Contains u.Name),
        idl.Records |> List.filter (fun r -> records.Contains r.Name)

    // -----------------------------------------------------------------------
    // Every field list the vocabulary declares, for the vocabulary-wide predicates.
    // -----------------------------------------------------------------------

    let private allFieldLists (idl: Idl) : IdlField list list =
        [ idl.NodeFields
          yield! idl.Kinds |> List.map _.Fields
          yield! idl.Ops |> List.map _.Fields
          yield! idl.Records |> List.map _.Fields
          yield! idl.Unions |> List.collect (fun u -> u.Cases |> List.map _.Fields) ]

    /// Whether any hosted slot in the vocabulary satisfies `pick`. Revision 732 — every case of the type
    /// is named, with no wildcard: the wildcard is how a slot held in a tuple, a set or a keyed map
    /// was not seen, and its helpers not emitted.
    let private declaresHostedWhere (pick: HostedCodec -> bool) (idl: Idl) : bool =
        let rec has (t: IdlType) =
            match t with
            | THosted h -> pick h
            | TList inner
            | TMap inner
            | TSet inner -> has inner
            | TRecord(_, args)
            | TUnion(_, args)
            | TTuple args -> args |> List.exists has
            | TKeyedMap(k, v) -> has k || has v
            | TStr
            | TInt
            | TBool
            | TFloat
            | TEnum _
            | TVar _
            | TNode
            | TKind
            | TOp
            | TClosure
            | TOpaque
            | TFn _
            | TJson
            | TInt64
            | TDecimal
            | TBytes
            | TTimeOfDay
            | TDuration -> false

        allFieldLists idl |> List.exists (List.exists (fun f -> has f.Type))

    // -----------------------------------------------------------------------
    // Revision 689 — which declarations are generic in `'Msg`. `TFn` lets a field carry a typed
    // closure over the host's message type; a declaration holding one (directly or through
    // anything that does) is emitted generic in `'Msg`, so the parameter stays confined to the
    // kinds that genuinely dispatch.
    // -----------------------------------------------------------------------

    /// The type names emitted generic in `'Msg` — union names, record names, `<Tag>Spec` names,
    /// plus `NodeKind` / `Node` when any kind qualifies.
    let msgCarrying (idl: Idl) : Set<string> =
        // Revision 732 — every case of the type is named, with no wildcard (a holder inside a tuple, a
        // set or a keyed map was not seen), and a record reference's arguments are read as a union
        // reference's are.
        let rec mentions (seen: Set<string>) (t: IdlType) =
            match t with
            | TFn s -> s.FSharp.Contains "'Msg"
            | TList inner
            | TMap inner
            | TSet inner -> mentions seen inner
            | TTuple args -> args |> List.exists (mentions seen)
            | TKeyedMap(k, v) -> mentions seen k || mentions seen v
            | TNode -> seen.Contains "Node"
            | TRecord(n, args)
            | TUnion(n, args) -> seen.Contains n || args |> List.exists (mentions seen)
            | TStr
            | TInt
            | TBool
            | TFloat
            | TEnum _
            | TVar _
            | TKind
            | TOp
            | TClosure
            | TOpaque
            | TJson
            | THosted _
            | TInt64
            | TDecimal
            | TBytes
            | TTimeOfDay
            | TDuration -> false

        let step (seen: Set<string>) =
            let fieldsMention (fs: IdlField list) =
                fs |> List.exists (fun f -> mentions seen f.Type)

            let unions =
                idl.Unions
                |> List.filter (fun u -> u.Cases |> List.exists (fun c -> fieldsMention c.Fields))
                |> List.map _.Name

            let records =
                idl.Records |> List.filter (fun r -> fieldsMention r.Fields) |> List.map _.Name

            let kinds =
                idl.Kinds
                |> List.filter (fun k -> fieldsMention k.Fields)
                |> List.map (fun k -> k.Tag + "Spec")

            // `NodeKind` wraps every spec, and `Node` wraps `NodeKind` — so one dispatching kind
            // makes the whole tree generic. That is the point.
            let tree =
                if
                    idl.Kinds
                    |> List.exists (fun k -> Set.contains (k.Tag + "Spec") (Set.ofList kinds))
                then
                    [ "NodeKind"; "Node" ]
                else
                    []

            Set.unionMany
                [ seen
                  Set.ofList unions
                  Set.ofList records
                  Set.ofList kinds
                  Set.ofList tree ]

        let rec fix (seen: Set<string>) =
            let next = step seen
            if next = seen then seen else fix next

        fix Set.empty

    // -----------------------------------------------------------------------
    // Revision 252 — WIRE EQUALITY. A declaration holding a host-only FUNCTION field has no
    // structural equality; one whose wire fields all compare takes custom equality over them.
    // -----------------------------------------------------------------------

    /// The declaration keys (`Node`, `R:<record>`, `S:<kind>`) that take custom equality over
    /// their wire fields: each holds a host-only closure field, is not generic in `'Msg`, and
    /// every wire field compares (fixpoint over the candidates). A projected kind's record is
    /// verbatim host source, so it neither qualifies nor counts as capable.
    let private wireEqualityKeys
        (idl: Idl)
        (msg: Set<string>)
        (kinds: IdlKind list)
        (projected: Set<string>)
        : Set<string> * (IdlType -> bool) =
        let fieldsOf (key: string) : IdlField list option =
            if key = "Node" then
                Some idl.NodeFields
            elif key.StartsWith "R:" then
                idl.Records
                |> List.tryFind (fun r -> r.Name = key.Substring 2)
                |> Option.map _.Fields
            elif key.StartsWith "S:" && not (projected.Contains(key.Substring 2)) then
                kinds |> List.tryFind (fun k -> k.Tag = key.Substring 2) |> Option.map _.Fields
            else
                None

        // A host-only field whose declared host type is a FUNCTION — the one kind of host-only
        // field that removes structural equality. A host-only DATA field compares already.
        let hostOnlyClosure (f: IdlField) =
            f.Opt = HostOnly
            && (match f.Type with
                | TFn s -> s.FSharp.Contains "->"
                | _ -> false)

        // Revision 732 — a record declaring a type parameter is generic as a message-carrying one is:
        // whether a member held at the parameter compares is its argument's to say, so the record
        // keeps the equality F# derives for it and takes no custom one.
        let generic (key: string) =
            if key = "Node" then
                msg.Contains "Node"
            elif key.StartsWith "R:" then
                msg.Contains(key.Substring 2)
                || idl.Records
                   |> List.exists (fun r -> r.Name = key.Substring 2 && not (List.isEmpty r.Params))
            else
                msg.Contains(key.Substring 2 + "Spec")

        let candidates =
            [ "Node"
              yield! idl.Records |> List.map (fun r -> "R:" + r.Name)
              yield! kinds |> List.map (fun k -> "S:" + k.Tag) ]
            |> List.filter (fun key ->
                not (generic key)
                && (fieldsOf key |> Option.exists (List.exists hostOnlyClosure)))
            |> Set.ofList

        let rec capable (granted: Set<string>) (visiting: Set<string>) (t: IdlType) : bool =
            match t with
            | TStr
            | TInt
            | TBool
            | TFloat
            | TEnum _
            | TJson
            | TClosure
            | TOpaque
            | TVar _
            | TInt64
            | TDecimal
            | TBytes
            | TTimeOfDay
            | TDuration -> true
            | TList inner
            | TMap inner
            | TSet inner -> capable granted visiting inner
            | TTuple args -> args |> List.forall (capable granted visiting)
            | TKeyedMap(k, v) -> capable granted visiting k && capable granted visiting v
            | TRecord(n, args) ->
                args |> List.forall (capable granted visiting)
                && declCapable granted visiting ("R:" + n)
            | TNode -> declCapable granted visiting "Node"
            | TUnion(n, args) ->
                args |> List.forall (capable granted visiting)
                && (match CodegenLookup.tryUnion idl n with
                    | Some u when not (msg.Contains n) && not (Set.contains ("U:" + n) visiting) ->
                        u.Cases
                        |> List.forall (fun c ->
                            c.Fields
                            |> List.forall (fun f ->
                                not (hostOnlyClosure f)
                                && (f.Opt = HostOnly || capable granted (Set.add ("U:" + n) visiting) f.Type)))
                    | Some u when Set.contains ("U:" + n) visiting -> true
                    | _ -> false)
            | TFn _
            | THosted _
            | TKind
            | TOp -> false

        and declCapable (granted: Set<string>) (visiting: Set<string>) (key: string) : bool =
            if Set.contains key granted || Set.contains key visiting then
                true
            else
                let visiting = Set.add key visiting

                let own =
                    match fieldsOf key with
                    | Some fs ->
                        fs
                        |> List.forall (fun f ->
                            not (hostOnlyClosure f) && (f.Opt = HostOnly || capable granted visiting f.Type))
                    | None -> false

                // The node's equality also reaches every kind it can carry.
                own
                && (key <> "Node"
                    || kinds |> List.forall (fun k -> declCapable granted visiting ("S:" + k.Tag)))

        let wireFieldsCapable (granted: Set<string>) (key: string) =
            let own =
                fieldsOf key
                |> Option.defaultValue []
                |> List.filter (fun f -> f.Opt <> HostOnly)
                |> List.forall (fun f -> capable granted (Set.singleton key) f.Type)

            own
            && (key <> "Node"
                || kinds
                   |> List.forall (fun k -> declCapable granted (Set.singleton key) ("S:" + k.Tag)))

        let rec fixpoint (granted: Set<string>) =
            let next = granted |> Set.filter (wireFieldsCapable granted)
            if next = granted then granted else fixpoint next

        // Revision 749 — the keys, and `capable` over them: whether a value of a type compares.
        let granted = fixpoint candidates
        granted, capable granted Set.empty

    /// Revision 749 (D309) — whether a value of type `t` supports F#'s `=` in a module of `idl`: the field
    /// test [[wireEqualityKeys]] runs, over the declarations it grants custom equality. Every kind is
    /// read as projected (host source, which the test cannot see), so a type holding a node does not
    /// compare here: `true` only where `=` compiles whatever projection the module declares.
    let compares (idl: Idl) : IdlType -> bool =
        snd (wireEqualityKeys idl (msgCarrying idl) idl.Kinds (idl.Kinds |> List.map _.Tag |> Set.ofList))

    // -----------------------------------------------------------------------
    // Node holders — the reached declarations that hold a node at any depth.
    // -----------------------------------------------------------------------

    /// Whether a value of type `t` holds a node, given the holder set `hs`.
    let rec holdsIn (hs: Set<string>) (t: IdlType) =
        match t with
        | TNode -> true
        | TList i
        | TMap i -> holdsIn hs i
        | TRecord(n, args)
        | TUnion(n, args) -> hs.Contains n || List.exists (holdsIn hs) args
        | _ -> false

    /// The record / union names among `unions` and `records` that hold a node at any depth
    /// (fixpoint; a node held through a type argument counts, and is refused where it is met).
    let private nodeHolders (unions: IdlUnion list) (records: IdlRecord list) : Set<string> =
        let step (hs: Set<string>) =
            let us =
                unions
                |> List.filter (fun u ->
                    u.Cases
                    |> List.exists (fun c -> c.Fields |> List.exists (fun f -> holdsIn hs f.Type)))
                |> List.map _.Name

            let rs =
                records
                |> List.filter (fun r -> r.Fields |> List.exists (fun f -> holdsIn hs f.Type))
                |> List.map _.Name

            Set.unionMany [ hs; Set.ofList us; Set.ofList rs ]

        let rec fix hs =
            let next = step hs
            if next = hs then hs else fix next

        fix Set.empty

    // -----------------------------------------------------------------------
    // Revision 525 — the wire reach, monomorphised (see [[WireReach]]).
    // -----------------------------------------------------------------------

    /// The fields a declaration puts on the wire — every one but a host-only field.
    let private onWire (fields: IdlField list) : IdlField list =
        fields |> List.filter (fun f -> f.Opt <> HostOnly)

    /// One wire type's identity: two closed types with one key are one entry of the reach. A
    /// hosted slot is its declared wire form, or a verbatim JSON value when it declares none; a
    /// signature and a closure are one sentinel. A hosted slot that declares a FORMAT is its wire
    /// form under that format (Revision 732): the format is a contract on the wire, which the JSON
    /// schema's names ([[instName]]) state, so two instantiations that differ only there are two
    /// entries, as they are two definitions.
    let rec private wireKey (t: IdlType) : string =
        match t with
        | THosted h ->
            match h.Wire, h.Format with
            | Some w, Some format -> "hosted_" + HostedFormat.name format + "(" + wireKey w + ")"
            | Some w, None -> wireKey w
            | None, _ -> "json"
        | TJson -> "json"
        | TFn _
        | TClosure -> "closure"
        | TOpaque -> "opaque"
        | TStr -> "str"
        | TInt -> "int"
        | TBool -> "bool"
        | TFloat -> "float"
        | TNode -> "node"
        | TKind -> "kind"
        | TOp -> "op"
        | TVar v -> "var_" + v
        | TEnum n -> "enum_" + n
        | TRecord(n, args) -> "record_" + n + "(" + (args |> List.map wireKey |> String.concat ",") + ")"
        | TList inner -> "list_" + wireKey inner
        | TMap vt -> "map_" + wireKey vt
        | TUnion(n, args) -> "union_" + n + "(" + (args |> List.map wireKey |> String.concat ",") + ")"
        | TInt64 -> "int64"
        | TDecimal -> "decimal"
        | TBytes -> "bytes"
        | TTimeOfDay -> "timeOfDay"
        | TDuration -> "duration"
        | TTuple args -> "tuple(" + (args |> List.map wireKey |> String.concat ",") + ")"
        | TSet inner -> "set_" + wireKey inner
        | TKeyedMap(k, v) -> "keyedMap(" + wireKey k + "," + wireKey v + ")"

    /// Every instantiation a value on the wire holds from `roots`, each once, or why they cannot
    /// all be named (`Instantiations.reached`): what the wire reach asks before it walks, and the
    /// enumeration its own walk is held to.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let wireInstantiations (idl: Idl) (roots: IdlType list) : Result<IdlType list, string> =
        Instantiations.reached Instantiations.wire idl roots

    /// One step of the wire reach's walk (Revision 750), as the recursion it replaces took them: a type to
    /// visit, a type to place once what it holds is placed, a declaration's fields at a binding, and the
    /// point where what the node envelope reaches ends.
    [<RequireQualifiedAccess>]
    type private ReachStep =
        | Visit of IdlType
        | Place of IdlType
        | Fields of Map<string, IdlType> * IdlField list
        | Envelope

    let private wireReach (idl: Idl) (kinds: IdlKind list) : WireReach =
        let order = ResizeArray<IdlType>()
        let seen = System.Collections.Generic.HashSet<string>()
        let enums = ResizeArray<string>()
        let mutable envelopeReach = 0

        // A worklist of the recursion's own steps, in its order (Revision 750), so a chain of records as long
        // as a vocabulary declares is walked without exhausting the stack and places what it reaches in
        // the order the recursion placed it.
        let work = System.Collections.Generic.Stack<ReachStep>()

        let next (steps: ReachStep list) =
            for step in List.rev steps do
                work.Push step

        // One instance of a declaration: placed when first met, before what its fields reach at its
        // own arguments. A reference no binding can be made for reaches nothing.
        let instance (t: IdlType) (members: unit -> (Map<string, IdlType> * IdlField list list) option) =
            if seen.Add(wireKey t) then
                order.Add t

                match members () with
                | Some(subst, fieldLists) -> next (fieldLists |> List.map (fun fs -> ReachStep.Fields(subst, fs)))
                | None -> ()

        let visit (t: IdlType) =
            match t with
            | THosted h -> h.Wire |> Option.iter (ReachStep.Visit >> work.Push)
            | TEnum n ->
                if not (enums.Contains n) then
                    enums.Add n
            | TList inner
            | TMap inner
            | TSet inner ->
                if seen.Add(wireKey t) then
                    next [ ReachStep.Visit inner; ReachStep.Place t ]
            // Revision 639 — a tuple and a keyed map after what they hold; a text-borne scalar once, so
            // the F* model declares its canonical-spelling predicate where a member first reaches it.
            | TTuple args ->
                if seen.Add(wireKey t) then
                    next ((args |> List.map ReachStep.Visit) @ [ ReachStep.Place t ])
            | TKeyedMap(k, v) ->
                if seen.Add(wireKey t) then
                    next [ ReachStep.Visit k; ReachStep.Visit v; ReachStep.Place t ]
            | TInt64
            | TDecimal
            | TBytes
            | TTimeOfDay
            | TDuration ->
                if seen.Add(wireKey t) then
                    order.Add t
            | TNode ->
                if seen.Add "node" then
                    // Placed BEFORE its members are walked, so a kind that holds a node does not
                    // re-enter; the kinds come after everything the envelope reaches.
                    order.Add TNode

                    next (
                        [ ReachStep.Fields(Map.empty, idl.NodeFields); ReachStep.Envelope ]
                        @ (kinds |> List.map (fun k -> ReachStep.Fields(Map.empty, k.Fields)))
                    )
            | TRecord(n, args) ->
                instance t (fun () ->
                    CodegenLookup.tryRecord idl n
                    |> Option.bind (fun r ->
                        TypeParams.bindRecord r args |> Option.map (fun subst -> subst, [ r.Fields ])))
            | TUnion(n, args) ->
                instance t (fun () ->
                    CodegenLookup.tryUnion idl n
                    |> Option.bind (fun u ->
                        TypeParams.bind u args
                        |> Option.map (fun subst -> subst, u.Cases |> List.map _.Fields)))
            | _ -> ()

        let walkFrom (t: IdlType) =
            work.Push(ReachStep.Visit t)

            while work.Count > 0 do
                match work.Pop() with
                | ReachStep.Visit t -> visit t
                | ReachStep.Place t -> order.Add t
                | ReachStep.Fields(subst, fields) ->
                    next [ for f in onWire fields -> ReachStep.Visit(TypeParams.substitute subst f.Type) ]
                | ReachStep.Envelope -> envelopeReach <- order.Count

        // The walk ends only where the instantiations are finitely many, so that is asked first,
        // of the declarations; a depth reached says nothing of it either way. And it prints each
        // one it places (its key), so it is not walked where they are too many or too large to
        // print: an entry that reads the reach then reads why ([[WireReach.Unread]]).
        let roots =
            onWire idl.NodeFields @ (kinds |> List.collect (fun k -> onWire k.Fields))
            |> List.map _.Type

        match wireInstantiations idl roots with
        | Error why ->
            { FromEnvelope = [ TNode ]
              FromKinds = []
              Enums = []
              Unread = Some why }
        | Ok _ ->
            walkFrom TNode
            let all = List.ofSeq order

            { FromEnvelope = List.truncate envelopeReach all
              FromKinds = List.skip envelopeReach all
              Enums = List.ofSeq enums
              Unread = None }

    // -----------------------------------------------------------------------
    // Revision 539 — the canonical-form declarations (DECISIONS.md D190): whether a vocabulary declares
    // them, so a module whose vocabulary declares none takes none of the helpers that apply them.
    // -----------------------------------------------------------------------

    /// Every field list of the vocabulary: each kind's, op's, union case's and record's, and the node
    /// envelope's.
    let fieldLists (idl: Idl) : IdlField list list =
        [ for k in idl.Kinds do
              yield k.Fields
          for o in idl.Ops do
              yield o.Fields
          for u in idl.Unions do
              for c in u.Cases do
                  yield c.Fields
          for r in idl.Records do
              yield r.Fields
          yield idl.NodeFields ]

    /// Whether any declared type in the vocabulary is of the wider data universe.
    let rec private widerType (t: IdlType) : bool =
        match t with
        | TInt64
        | TDecimal
        | TBytes
        | TTimeOfDay
        | TDuration
        | TTuple _
        | TSet _
        | TKeyedMap _ -> true
        | TList i
        | TMap i -> widerType i
        | TRecord(_, args)
        | TUnion(_, args) -> args |> List.exists widerType
        | THosted { Wire = Some w } -> widerType w
        | _ -> false

    /// Whether the vocabulary declares a type of the wider data universe anywhere.
    let reachesWider (idl: Idl) : bool =
        fieldLists idl |> List.exists (List.exists (fun f -> widerType f.Type))

    /// Whether a field declares an alias or a presence condition: the one question every backend asks
    /// before it reads a member other than under its one name ([[memberReading]]).
    let fieldDeclaresAliasOrCondition (f: IdlField) : bool =
        not (List.isEmpty f.Aliases) || f.Presence.IsSome

    /// Whether the vocabulary declares a member's alias, an enum case's alias or a presence condition
    /// anywhere; a TypeScript module whose vocabulary declares none carries none of the helpers (D289.3).
    let declaresAliasOrCondition (idl: Idl) : bool =
        (fieldLists idl |> List.exists (List.exists fieldDeclaresAliasOrCondition))
        || (idl.Enums
            |> List.exists (fun e -> e.Aliases |> List.exists (fun (_, a) -> not (List.isEmpty a))))

    /// A member's spellings ([[WireForm.spellings]]); `NoInlining`, since it reads an internal of
    /// another assembly (D129).
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let private spellingsOf (f: IdlField) : string list = WireForm.spellings f

    /// The wire values a sibling holding `v` at `t` is read as ([[WireForm.scalarSpellings]]).
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let private scalarSpellingsOf (idl: Idl) (t: IdlType) (v: IdlValue) : JVal list = WireForm.scalarSpellings idl t v

    /// Revision 723 (DECISIONS.md D288) — how a decoder reads the member `f` of `fields`: under its spellings
    /// and its presence condition, the test evaluated over the raw object with each sibling read under its
    /// own spellings, as `WireForm.readMember` reads it in the interpreter. `None` for a member declaring
    /// neither, which every backend reads under its one name. The F# and TypeScript decoders print this.
    let memberReading (idl: Idl) (fields: IdlField list) (f: IdlField) : MemberReading option =
        let sibling (name: string) =
            fields |> List.tryFind (fun g -> g.Name = name)

        let spellingsNamed (name: string) =
            match sibling name with
            | Some g -> spellingsOf g
            | None -> [ name ]

        let presence =
            match f.Presence with
            | None -> PresenceReading.Unconditional
            | Some(WhenPresent s) -> PresenceReading.SiblingPresent(spellingsNamed s)
            | Some(WhenAbsent s) -> PresenceReading.SiblingAbsent(spellingsNamed s)
            | Some(WhenEquals(s, v)) ->
                let values, absent =
                    match sibling s with
                    | Some g ->
                        scalarSpellingsOf idl g.Type v,
                        (match g.Opt with
                         | OmitDefault d -> d = v
                         | _ -> false)
                    | None -> [], false

                PresenceReading.SiblingEquals(spellingsNamed s, values, absent)
            | Some WhenNonEmpty -> PresenceReading.SelfNonEmpty

        if not (fieldDeclaresAliasOrCondition f) then
            None
        else
            Some
                { Spellings = spellingsOf f
                  Presence = presence }

    // -----------------------------------------------------------------------
    // Revision 525 — the ONE admissibility of a declared default (see [[Literal]]).
    // -----------------------------------------------------------------------

    /// The declared default `v` at the type `t` as a typed [[Literal]], or the refusal every
    /// backend gives it. Admitted: a well-formed string; an int; a bool; a finite float (an int
    /// authored at a float slot reads as one); an enum's WIRE spelling, resolved to its host case
    /// through [[IdlEnum.CaseOf]] (a host case name the wire does not use is refused — Revision 292);
    /// the empty list; the empty map and a JSON value at a `TJson` slot whose strings are well-formed
    /// and whose numbers are finite (Revision 539); a declared record; a declared union case at the
    /// declared arity that is not the union's declared TRANSPARENT case (the 2026-09-13 ruling: the
    /// case encodes bare, so no host can test for it on the wire). Revision 656 — at the wider data
    /// universe's types (D251): a 64-bit integer, a decimal, bytes, a time of day and a duration in
    /// the ONE canonical spelling its reader admits ([[ScalarText]]); a tuple at its declared arity
    /// (each item admitted at its component); the empty set and the empty keyed map. A spelling that
    /// is not canonical is refused and never repaired, as the encoder refuses it. Everything else — a
    /// non-empty map, set or keyed map, a closure or hosted value, a non-empty list, an unpaired
    /// surrogate, a non-finite float — is refused.
    let literal (idl: Idl) (t: IdlType) (v: IdlValue) : Result<Literal, CodegenError> =
        let refuse () =
            Error(CodegenError.UnsupportedDefault(t, v))

        let rec spellable (j: JVal) =
            match j with
            | JStr s -> SourceLit.isWellFormed s
            | JFloat f -> System.Double.IsFinite f
            | JInt _
            | JBool _ -> true
            | JArr xs -> List.forall spellable xs
            | JObj ms -> ms |> List.forall (fun (k, x) -> SourceLit.isWellFormed k && spellable x)

        match t, v with
        | TStr, VStr s when not (SourceLit.isWellFormed s) -> refuse ()
        | TStr, VStr s -> Ok(Literal.Str s)
        | TInt, VInt i -> Ok(Literal.Int i)
        | TBool, VBool b -> Ok(Literal.Bool b)
        | TFloat, VFloat f when System.Double.IsFinite f -> Ok(Literal.Float f)
        | TFloat, VInt i -> Ok(Literal.Float(float i))
        | TEnum n, VEnum spelling ->
            match CodegenLookup.tryEnum idl n |> Option.bind (fun e -> e.CaseOf spelling) with
            | Some case -> Ok(Literal.Enum(n, case))
            | None -> refuse ()
        | TList _, VList [] -> Ok Literal.EmptyList
        | TMap _, VMap [] -> Ok Literal.EmptyMap
        | TInt64, VStr s when ScalarText.isInt64 s ->
            Ok(Literal.Int64(System.Int64.Parse(s, System.Globalization.CultureInfo.InvariantCulture)))
        | (TDecimal, VStr s) when ScalarText.isDecimal s -> Ok(Literal.Text(t, s))
        | (TTimeOfDay, VStr s) when ScalarText.isTimeOfDay s -> Ok(Literal.Text(t, s))
        | (TDuration, VStr s) when ScalarText.isDuration s -> Ok(Literal.Text(t, s))
        | TBytes, VStr s when ScalarText.isBytes s -> Ok(Literal.Bytes(s, System.Convert.FromBase64String s))
        | TTuple cs, VList xs when List.length cs = List.length xs -> Ok(Literal.Tuple(cs, xs))
        | TSet _, VList [] -> Ok Literal.EmptySet
        | TKeyedMap _, VList [] -> Ok Literal.EmptyKeyedMap
        | TJson, VJson j when spellable j -> Ok(Literal.Json j)
        | TRecord(n, args), VRecord authored ->
            match CodegenLookup.tryRecord idl n with
            | Some r when List.length r.Params = List.length args -> Ok(Literal.Record(r, args, authored))
            | _ -> refuse ()
        | TUnion(n, args), VUnion(tag, authored) ->
            match CodegenLookup.tryUnion idl n with
            | Some u when
                List.length u.Params = List.length args
                && TransparentUnion.tag idl.Harden u <> (u.CaseByWireTag tag |> Option.map _.Tag)
                ->
                match u.CaseByWireTag tag with
                // Revision 550 — a case-level host codec's case holds a host payload a literal cannot spell.
                | Some c when c.Hosted.IsSome -> refuse ()
                | Some c -> Ok(Literal.Union(u, args, c, authored))
                | None -> refuse ()
            | _ -> refuse ()
        | _ -> refuse ()

    /// Revision 524 (511.t4) — the ONE presence rule for a member's value: the member's declared
    /// optionality and the value offered for it (authored, or declared as a default; `VAbsent`
    /// reads as none) at the [[ValueSite]] asking. Every backend prints the answer; none decides it.
    let memberValue (site: ValueSite) (opt: Optionality) (offered: IdlValue option) : MemberValue =
        let value =
            match offered with
            | Some VAbsent
            | None -> None
            | Some v -> Some v

        match opt, value with
        | Optional, Some v -> MemberValue.Optional v
        | Optional, None -> MemberValue.Absent
        | OmitDefault _, Some v when site <> ValueSite.Constructor -> MemberValue.Carries v
        | OmitDefault d, _ -> MemberValue.IdentityDefault d
        | Required, Some v -> MemberValue.Carries v
        | Required, None when site = ValueSite.Constructor -> MemberValue.Parameter
        | Required, None -> MemberValue.Refused VAbsent
        | HostOnly, v when site = ValueSite.Literal -> MemberValue.Refused(defaultArg v VAbsent)
        | HostOnly, _ -> MemberValue.Placeholder

    // -----------------------------------------------------------------------
    // The resolution.
    // -----------------------------------------------------------------------

    let private build
        (idl: Idl)
        (projections: Map<string, KindProjection>)
        (kinds: IdlKind list)
        (enums: IdlEnum list, unions: IdlUnion list, records: IdlRecord list)
        : Decl =
        let msg = msgCarrying idl

        { Idl = idl
          Kinds = kinds
          Enums = enums
          Unions = unions
          Records = records
          Projections = projections
          Msg = msg
          EqualityCapable =
            fst (wireEqualityKeys idl msg kinds (projections |> Map.toList |> List.map fst |> Set.ofList))
          NodeHolders = nodeHolders unions records
          Obsolete = Annotations.emitsObsolete idl
          Hosted = declaresHostedWhere (fun _ -> true) idl
          HostedFormat = declaresHostedWhere _.Format.IsSome idl
          Envelope =
            { Kind =
                match idl.Wire.NodeEnvelope with
                | NodeEnvelopeShape.NestedKind -> KindPlacement.NestedUnder "kind"
                | NodeEnvelopeShape.FlatKind -> KindPlacement.Merged
              Members = idl.NodeFields }
          Wire = wireReach idl kinds }

    /// Resolve `idl` for the kinds named by `kindTags` (a tag the vocabulary does not declare
    /// selects nothing), with the host projections `projections` (empty where the target has
    /// none): the selected kinds and what they REACH. The module targets read this.
    let resolve (idl: Idl) (projections: Map<string, KindProjection>) (kindTags: string list) : Decl =
        let kinds = kindTags |> List.choose (fun t -> CodegenLookup.tryKind idl t)
        build idl projections kinds (referenced idl kinds)

    /// The resolution of EVERY declaration, reached or not, with no host projections — the
    /// selection of the whole-vocabulary targets (the JSON schema, `fsharpTypes`), which state
    /// each declaration whether or not a kind reaches it.
    let declared (idl: Idl) : Decl =
        build idl Map.empty idl.Kinds (idl.Enums, idl.Unions, idl.Records)

    // -----------------------------------------------------------------------
    // Reads over a resolution.
    // -----------------------------------------------------------------------

    /// The reached union declared as `name`.
    let tryUnion (d: Decl) (name: string) : IdlUnion option =
        d.Unions |> List.tryFind (fun u -> u.Name = name)

    /// The reached record declared as `name`.
    let tryRecord (d: Decl) (name: string) : IdlRecord option =
        d.Records |> List.tryFind (fun r -> r.Name = name)

    /// The tag of the union's declared transparent case, if it declares one.
    let transparentTag (d: Decl) (u: IdlUnion) : string option = TransparentUnion.tag d.Idl.Harden u

    /// How the case `c` of union `u` is laid out on the wire — see [[CaseLayout]].
    let caseLayout (d: Decl) (u: IdlUnion) (c: IdlUnionCase) : CaseLayout =
        match transparentTag d u with
        | Some ttag when ttag = c.Tag ->
            match c.Fields with
            | [ f ] -> CaseLayout.Bare(Ok f)
            // Revision 877 — no public entry reaches this: the declaration check refuses a transparent case
            // without exactly one field. The match over the case's fields needs the arm.
            | _ -> CaseLayout.Bare(Error(transparentArity u.Name c.Tag))
        | _ -> CaseLayout.Tagged

    /// The union's declared transparent case, if it declares one.
    let transparentCase (d: Decl) (u: IdlUnion) : IdlUnionCase option =
        transparentTag d u
        |> Option.bind (fun ttag -> u.Cases |> List.tryFind (fun c -> c.Tag = ttag))

    /// Whether `t` reaches the union `target` at any depth, through any reached declaration. Each
    /// declaration is read once (Revision 748): a set per path read a diamond once per path.
    let reaches (d: Decl) (target: string) (t: IdlType) : bool =
        let read = System.Collections.Generic.HashSet<string>()

        let rec go (t: IdlType) =
            match t with
            | TUnion(n, args) ->
                n = target
                || List.exists go args
                || (read.Add("union " + n)
                    && (tryUnion d n
                        |> Option.exists (fun u ->
                            u.Cases |> List.exists (fun c -> c.Fields |> List.exists (fun f -> go f.Type)))))
            | TRecord(n, args) ->
                List.exists go args
                || (read.Add("record " + n)
                    && (tryRecord d n
                        |> Option.exists (fun r -> r.Fields |> List.exists (fun f -> go f.Type))))
            | TList i
            | TMap i -> go i
            | _ -> false

        go t

    let private refuse (construct: string) (principle: string) (alternative: string) : Result<'a, CodegenError> =
        Error(CodegenError.UnsupportedConstruct(construct, principle, alternative))

    // -----------------------------------------------------------------------
    // The instance name of a type: what a definition stated once per instantiation is filed under
    // (the JSON schema's `$defs`).
    //
    // A name is WORDS joined by `_`, in prefix order: a declaration and then its arguments, a
    // collection and then what it holds (`Binding_float`, `Binding_list_SelectOption`,
    // `Pair_Ranged_int_str`). A word is one of the fixed words below or a declared name, and three
    // spellings keep the list readable back:
    //
    //   * a declared name's own `_` is written `_0`, so a `_` that a `0` does not follow is always a
    //     separator (no word starts with a digit);
    //   * a declared name spelled as a fixed word is written after `_1` (a record named `list` is
    //     `_1list`), so a fixed word is never a declaration;
    //   * a type parameter is written after `_2`.
    //
    // Every word then says how many words follow it: a fixed word by itself (`tuple3` holds three),
    // a declared name by its declaration. So, in a vocabulary whose references each apply a
    // declaration to as many arguments as it declares, two types with one name are one type: the
    // name is INJECTIVE. An instantiation's name holds a separator and a declared name's holds
    // none, so no instantiation is named as a declaration is, nor as `Node`, `NodeKind` or `TreeOp`.
    // And the name is a function of the type alone: it does not move when a neighbour is declared.
    //
    // The type named is the type ON THE WIRE. A hosted slot is named by what it states there (its
    // declared wire form and format, never its host type or codec), and a function by the one
    // sentinel it is: two types that differ only there state one definition, under one name.
    // -----------------------------------------------------------------------

    /// The fixed word of a hosted slot that declares a wire form and this format.
    let private hostedWord (format: HostedFormat) : string =
        match format with
        | HostedFormat.Date -> "hostedDate"
        | HostedFormat.DateTime -> "hostedDateTime"
        | HostedFormat.Uuid -> "hostedUuid"

    /// The fixed word of a tuple of `arity` components.
    let private tupleWord (arity: int) : string = sprintf "tuple%d" arity

    /// Whether `n` is spelled as a fixed word of an instance name: one of the words [[instName]]
    /// writes for a type that is not a declaration. `IdlDeriveTests` holds the two to each other.
    let isNameWord (n: string) : bool =
        let fixedWords =
            [ "str"
              "int"
              "bool"
              "float"
              "json"
              "opaque"
              "closure"
              "Node"
              "NodeKind"
              "TreeOp"
              "int64"
              "decimal"
              "bytes"
              "timeOfDay"
              "duration"
              "list"
              "map"
              "set"
              "keyedMap"
              "hosted"
              "hostedAs" ]
            @ (HostedFormat.all |> List.map hostedWord)

        List.contains n fixedWords
        || (n.StartsWith "tuple"
            && n.Length > 5
            && n.Substring 5 |> Seq.forall (fun c -> c >= '0' && c <= '9'))

    /// A declared name as an instance name spells it: the name itself, unless it holds a `_` or is
    /// spelled as a fixed word. What every definition filed under a declaration's own name (an
    /// enum, a record, a union, a kind, an op) is filed under, so that no instantiation's name is
    /// one of them.
    let declaredName (n: string) : string =
        (if isNameWord n then "_1" else "") + n.Replace("_", "_0")

    /// Revision 749 (D309) — the first name a backend would file twice in one namespace, with what each
    /// filing is. A backend lists every `(name, what)` it files there, its own names beside the
    /// vocabulary's, and refuses by name what this finds rather than emitting a name twice. The check
    /// is per backend and not the declaration check's: a name one backend files twice may be one the
    /// others, and the interpreter, read without a collision.
    let filedTwice (filed: (string * string) list) : (string * string * string) option =
        filed
        |> List.groupBy fst
        |> List.tryPick (fun (name, entries) ->
            match entries with
            | (_, first) :: (_, second) :: _ -> Some(name, first, second)
            | _ -> None)

    /// The instance name of a type (the comment above): for a declaration that takes no argument
    /// its own name ([[declaredName]]), and for an instantiated generic union or record the name
    /// and then its arguments' (`Binding_float`, `Binding_list_SelectOption`). Total over
    /// `IdlType`, so a printer can name an instance for any slot it meets: the instantiation walk
    /// below names by this same function, so the set of instances EMITTED and the set REFERENCED
    /// are computed one way.
    let rec instName (t: IdlType) : string =
        let words (head: string) (parts: IdlType list) : string =
            head :: (parts |> List.map instName) |> String.concat "_"

        match t with
        | TStr -> "str"
        | TInt -> "int"
        | TBool -> "bool"
        | TFloat -> "float"
        | TJson -> "json"
        | THosted { Wire = None } -> "hosted"
        | THosted { Wire = Some wire; Format = None } -> words "hostedAs" [ wire ]
        | THosted { Wire = Some wire
                    Format = Some format } -> words (hostedWord format) [ wire ]
        | TOpaque -> "opaque"
        | TClosure
        | TFn _ -> "closure"
        | TNode -> "Node"
        | TKind -> "NodeKind"
        | TOp -> "TreeOp"
        | TEnum n -> declaredName n
        | TVar v -> "_2" + v.Replace("_", "_0")
        | TList inner -> words "list" [ inner ]
        | TMap vt -> words "map" [ vt ]
        | TRecord(n, args)
        | TUnion(n, args) -> words (declaredName n) args
        | TInt64 -> "int64"
        | TDecimal -> "decimal"
        | TBytes -> "bytes"
        | TTimeOfDay -> "timeOfDay"
        | TDuration -> "duration"
        | TTuple args -> words (tupleWord args.Length) args
        | TSet inner -> words "set" [ inner ]
        | TKeyedMap(k, v) -> words "keyedMap" [ k; v ]

    /// Revision 732 — a record's fields at the instantiation a reference applies: a member naming one
    /// of the record's parameters is here at its argument. The declared fields where the reference
    /// applies no argument, or one no binding can be made for.
    let recordFieldsAt (r: IdlRecord) (args: IdlType list) : IdlField list =
        match TypeParams.bindRecord r args with
        | Some subst when not subst.IsEmpty ->
            r.Fields
            |> List.map (fun f ->
                { f with
                    Type = TypeParams.substitute subst f.Type })
        | _ -> r.Fields

    /// Why a fold from `t` cannot read every record instantiation on its paths: they are infinitely
    /// many, the records it would read at one new instantiation after another without end
    /// ([[Instantiations.describe]]), or more, or larger, than an enumeration reads (Revision 732: a
    /// fold names each instantiation it enters), each with whether it is a cap rather than growth.
    /// `None` where it reads them all.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let private foldUnread (idl: Idl) (t: IdlType) : (string * bool) option =
        match Instantiations.unread Instantiations.folded idl [ t ] with
        | None -> None
        | Some why -> Some(why, (why = Instantiations.exceeds || why = Instantiations.oversized))

    /// Whether a value of type `t` holds a value of the union `u` where a fold over `u` descends
    /// (a list, an option, a map, a record), given the record instantiations that hold one.
    let rec foldHolds (holders: Set<string>) (u: IdlUnion) (t: IdlType) : bool =
        match t with
        | TUnion(n, _) -> n = u.Name
        | TList i
        | TMap i -> foldHolds holders u i
        | TRecord _ -> holders.Contains(instName t)
        | _ -> false

    /// The instantiations `entered` (each with its members and the instantiations they name, in the
    /// first-entered `order`) that reach one of `direct`, whose own member holds `u`: one pass backwards
    /// along the names, each instantiation queued once.
    let private holding
        (u: IdlUnion)
        (entered: System.Collections.Generic.Dictionary<string, IdlType * IdlField list * ResizeArray<string>>)
        (order: ResizeArray<string>)
        (direct: System.Collections.Generic.HashSet<string>)
        : FoldReach =
        let namedBy = System.Collections.Generic.Dictionary<string, ResizeArray<string>>()

        for key in order do
            let _, _, names = entered[key]

            for n in names do
                if not (namedBy.ContainsKey n) then
                    namedBy[n] <- ResizeArray()

                namedBy[n].Add key

        let holders = System.Collections.Generic.HashSet<string>(direct)
        let queue = System.Collections.Generic.Queue<string>(direct)

        while queue.Count > 0 do
            match namedBy.TryGetValue(queue.Dequeue()) with
            | true, namers ->
                for n in namers do
                    if holders.Add n then
                        queue.Enqueue n
            | _ -> ()

        let holders = Set.ofSeq holders

        { Holders = holders
          Records =
            [ for key in order do
                  if holders.Contains key then
                      let t, fields, _ = entered[key]
                      t, fields |> List.filter (fun f -> foldHolds holders u f.Type) ] }

    /// Revision 748 (D308) — what a fold over `u` reads from its cases' member types `roots`
    /// ([[FoldReach]]), refusing a recursion it cannot follow: at other type arguments, through
    /// another union, or through a record it would read at infinitely many instantiations, or more, or
    /// larger, than an enumeration reads (Revision 732). The roots are asked in order, so a refusal names
    /// the first member that meets one. A record is read at the instantiation the reference applies,
    /// once however many paths reach it, and whether it holds the union is then asked of the
    /// instantiations once, backwards from those a member of which holds it: the cost is linear in
    /// the instantiations and their members, where a set per path cost a reading per path.
    /// Host-neutral: the F# and TypeScript folds read the same analysis.
    let foldReach (d: Decl) (u: IdlUnion) (roots: IdlType list) : Result<FoldReach, CodegenError> =
        let entered =
            System.Collections.Generic.Dictionary<string, IdlType * IdlField list * ResizeArray<string>>()

        let order = ResizeArray<string>()
        let direct = System.Collections.Generic.HashSet<string>()

        // The member type `t`: whether it holds the union itself, each record it reaches named into `into`.
        let rec walk (into: ResizeArray<string>) (t: IdlType) : Result<bool, CodegenError> =
            match t with
            | TUnion(n, args) when n = u.Name ->
                if args = (u.Params |> List.map TVar) then
                    Ok true
                else
                    refuse
                        (sprintf "a fold over '%s', which recurses at other type arguments" u.Name)
                        "the fold visits nested values of the union's own instantiation"
                        "recurse at the declared type parameters, or do not request the fold"
            | TUnion(n, _) when reaches d u.Name t ->
                refuse
                    (sprintf "a fold over '%s', which recurses through the union '%s'" u.Name n)
                    "the fold descends lists, options, maps and records, and a recursion through another union would leave the nested values it holds unvisited"
                    "recurse through a list, an option, a map or a record, or do not request the fold"
            | TList i
            | TMap i -> walk into i
            | TRecord(n, args) ->
                match tryRecord d n with
                | Some r ->
                    into.Add(instName t)
                    enter t (recordFieldsAt r args) |> Result.map (fun () -> false)
                | None -> Ok false
            | _ -> Ok false

        // An instantiation entered once, its members walked in order up to the first refusal.
        and enter (t: IdlType) (fields: IdlField list) : Result<unit, CodegenError> =
            let key = instName t

            if entered.ContainsKey key then
                Ok()
            else
                let names = ResizeArray<string>()
                entered[key] <- (t, fields, names)
                order.Add key

                fields
                |> List.fold
                    (fun acc f ->
                        acc
                        |> Result.bind (fun () ->
                            walk names f.Type
                            |> Result.map (fun self ->
                                if self then
                                    direct.Add key |> ignore)))
                    (Ok())

        let read (t: IdlType) : Result<unit, CodegenError> =
            match foldUnread d.Idl t with
            | Some(why, true) ->
                refuse
                    (sprintf "a fold over '%s' through %s" u.Name why)
                    "the fold reads a record at each instantiation on its path, so they must be few enough to read"
                    "recurse at a fixed argument, or do not request the fold"
            | Some(growth, false) ->
                refuse
                    (sprintf "a fold over '%s' through %s" u.Name growth)
                    "the fold reads a record at each instantiation on its path, and this one names a new instantiation at every step"
                    "recurse at a fixed argument, or do not request the fold"
            | None -> walk (ResizeArray()) t |> Result.map ignore

        roots
        |> List.fold (fun acc t -> acc |> Result.bind (fun () -> read t)) (Ok())
        |> Result.map (fun () -> holding u entered order direct)

    /// Every projected record's declared field types name declarations the module emits — a
    /// type the module does not declare is one no derived member could walk, and would emit
    /// source that does not compile. Checked whatever is requested; it changes no byte of an
    /// admitted module, and is vacuous where there are no projections.
    let projectionsDeclared (d: Decl) : Result<unit, CodegenError> =
        let declared =
            Set.unionMany
                [ d.Unions |> List.map _.Name |> Set.ofList
                  d.Records |> List.map _.Name |> Set.ofList
                  d.Idl.Enums |> List.map _.Name |> Set.ofList ]

        let rec names (t: IdlType) : string list =
            match t with
            | TEnum n -> [ n ]
            | TRecord(n, args)
            | TUnion(n, args) -> n :: List.collect names args
            | TList i
            | TMap i -> names i
            | _ -> []

        let undeclaredIn =
            d.Projections
            |> Map.toList
            |> List.collect (fun (tag, p) ->
                p.RecordFields
                |> Option.defaultValue []
                |> List.collect (fun f ->
                    names f.Type
                    |> List.filter (fun n -> not (declared.Contains n))
                    |> List.map (fun n -> tag, f.Name, n)))

        match undeclaredIn with
        | [] -> Ok()
        | (tag, field, n) :: _ ->
            refuse
                (sprintf "the projected record field '%s.%s' at the undeclared type '%s'" tag field n)
                "a projected record's declared fields name declarations the module emits, so every derivation over them can walk what they hold"
                "declare the field at a type the selected kinds reach, or correct the name"

    // -----------------------------------------------------------------------
    // ref-1068 — the instantiations of every GENERIC union, monomorphised.
    // -----------------------------------------------------------------------

    /// Why a walk of every instantiation WRITTEN in a wire member cannot name them all from
    /// `roots`, or `None` where it can (`Instantiations.unread`).
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let private writtenUnread (idl: Idl) (roots: IdlType list) : string option =
        Instantiations.unread Instantiations.written idl roots

    /// Every instantiation of a generic union and of a generic record (Revision 732) the vocabulary
    /// names on the wire, each keyed and ordered by instance name ([[instName]], which is injective
    /// over what a type states on the wire, so one key is one definition). ONE worklist over the
    /// wire fields of every declaration (an instantiation's own fields substituted before being
    /// walked), a hosted slot's declared wire form included, because a record's instantiation
    /// names a union's and a union's a record's. A vocabulary whose
    /// instantiations are infinitely many, or more than an enumeration reads, is a typed refusal in
    /// the sentence that says which ([[writtenUnread]]); every other is walked to its end.
    let private instantiated
        (idl: Idl)
        : Result<Instantiation<IdlUnion> list * Instantiation<IdlRecord> list, CodegenError> =
        let generics =
            idl.Unions
            |> List.filter (fun u -> not (List.isEmpty u.Params))
            |> List.map (fun u -> u.Name, u)
            |> Map.ofList

        let wireFields (fields: IdlField list) =
            fields |> List.filter (fun f -> f.Opt <> HostOnly)

        let mutable found: Map<string, Instantiation<IdlUnion>> = Map.empty
        let mutable foundRecords: Map<string, Instantiation<IdlRecord>> = Map.empty
        let mutable queue: IdlType list = []

        let rec discover (t: IdlType) =
            match t with
            | TList inner -> discover inner
            | TMap vt -> discover vt
            | TSet inner -> discover inner
            | TTuple args -> args |> List.iter discover
            | TKeyedMap(k, v) ->
                discover k
                discover v
            // A hosted slot's declared wire form is stated by the schema as that type, so an
            // instantiation named only there is named too.
            | THosted { Wire = Some wire } -> discover wire
            | TUnion(n, args) when not (List.isEmpty args) ->
                args |> List.iter discover
                let key = instName t

                if not (Map.containsKey key found) then
                    match Map.tryFind n generics with
                    | None -> ()
                    | Some u when List.length u.Params <> List.length args -> ()
                    | Some u ->
                        let subst = TypeParams.bind u args |> Option.defaultValue Map.empty

                        found <-
                            Map.add
                                key
                                { Name = key
                                  Declaration = u
                                  Subst = subst }
                                found

                        queue <- t :: queue
            | TRecord(n, args) when not (List.isEmpty args) ->
                args |> List.iter discover
                let key = instName t

                if not (Map.containsKey key foundRecords) then
                    match
                        CodegenLookup.tryRecord idl n
                        |> Option.map (fun r -> r, TypeParams.bindRecord r args)
                    with
                    | Some(r, Some subst) ->
                        foundRecords <-
                            Map.add
                                key
                                { Name = key
                                  Declaration = r
                                  Subst = subst }
                                foundRecords

                        queue <- t :: queue
                    // A reference no binding can be made for has no instantiation to name. The declaration
                    // check refuses it (Revision 877: every public entry takes a `CheckedIdl`), and the
                    // lookup's answer needs the arm.
                    | Some(_, None)
                    | None -> ()
            | _ -> ()

        // Every owner that declares no parameter: where the walk starts.
        let roots =
            [ for u in idl.Unions do
                  if List.isEmpty u.Params then
                      for c in u.Cases do
                          yield! wireFields c.Fields

              for r in idl.Records do
                  if List.isEmpty r.Params then
                      yield! wireFields r.Fields

              for k in idl.Kinds do
                  yield! wireFields k.Fields

              for o in idl.Ops do
                  yield! wireFields o.Fields

              yield! wireFields idl.NodeFields ]
            |> List.map _.Type

        match writtenUnread idl roots with
        | Some why ->
            Error(
                CodegenError.UnsupportedConstruct(
                    why,
                    "one definition is stated per instantiation, so the instantiations must be finitely many and few enough to state",
                    "recurse at a fixed argument"
                )
            )
        | None ->
            roots |> List.iter discover

            // Expand: an instantiation's own fields can name further ones. The walk ends, because
            // the instantiations are finitely many.
            while not (List.isEmpty queue) do
                let head = List.head queue
                queue <- List.tail queue

                match head, Map.tryFind (instName head) found, Map.tryFind (instName head) foundRecords with
                | TRecord _, _, Some i ->
                    for f in wireFields i.Declaration.Fields do
                        discover (TypeParams.substitute i.Subst f.Type)
                | TUnion _, Some i, _ ->
                    for c in i.Declaration.Cases do
                        for f in wireFields c.Fields do
                            discover (TypeParams.substitute i.Subst f.Type)
                | _ -> ()

            Ok(found |> Map.toList |> List.map snd, foundRecords |> Map.toList |> List.map snd)

    /// Every instantiation of a generic union the vocabulary names on the wire ([[instantiated]]).
    let instantiations (idl: Idl) : Result<Instantiation<IdlUnion> list, CodegenError> =
        instantiated idl |> Result.map fst

    /// Every instantiation of a generic record the vocabulary names on the wire ([[instantiated]]),
    /// an inline record's included: it has no object of its own, and its members are still walked.
    let recordInstantiations (idl: Idl) : Result<Instantiation<IdlRecord> list, CodegenError> =
        instantiated idl |> Result.map snd

    // -----------------------------------------------------------------------
    // Revision 474 (DECISIONS.md D220) — the INLINE declarations. Each reads `Fuaran.Core.Idl`'s
    // internal lowering, so each is `NoInlining` (D129).
    // -----------------------------------------------------------------------

    /// The inline declaration `t` names, if it names one — see [[InlineSlot]].
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let inlineSlot (idl: Idl) (t: IdlType) : InlineSlot option =
        match WireForm.inlineRecord idl t, WireForm.keyedUnion idl t with
        | Some r, _ ->
            Some(
                InlineSlot.Record
                    { Decl = r.Decl
                      Args = r.Args
                      Fields = WireForm.instantiatedFields r }
            )
        | _, Some(u, keyed) -> Some(InlineSlot.Keyed(u, keyed))
        | None, None -> None

    /// Whether the union is presence-keyed.
    let isKeyed (u: IdlUnion) : bool =
        u.Discrimination <> UnionDiscrimination.Tagged

    /// Revision 723 — the refusal of a host encoder whose presence condition names a sibling the owner
    /// does not declare. Revision 877 — no public entry reaches it: the declaration check refuses the
    /// condition and every entry takes a `CheckedIdl`. Kept because each caller's sibling lookup
    /// answers an option and the match needs its `None` arm.
    let undeclaredSibling (self: IdlField) (sibling: string) : CodegenError =
        CodegenError.UnsupportedConstruct(
            sprintf "the presence condition of field '%s', which names '%s', no member of its owner" self.Name sibling,
            "a presence condition reads a sibling member of the same owner (D190.2)",
            "correct the declaration — `Declare.errors` names every fault of the vocabulary"
        )

    /// A presence-keyed union's roster — see [[WireForm.keyedRoster]].
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let keyedRoster (u: IdlUnion) : string list = WireForm.keyedRoster u

    /// The interpreter's encoding of `v` at `t` (D129: the one call across the assembly boundary).
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let private encodedAt (idl: Idl) (t: IdlType) (v: IdlValue) : Result<JVal, string> = Encode.valueJson idl t v

    /// A keyed case's synthesised members as the wire values the encoder writes, each the
    /// interpreter's encoding of its declared value at the member's type, beside that type: Revision 745 —
    /// a reader decodes the member at it and compares the value (DECISIONS.md D220.3).
    let synthesisedJson (idl: Idl) (u: IdlUnion) (k: KeyedCase) : Result<(string * IdlType * JVal) list, CodegenError> =
        k.Synthesised
        |> List.map (fun (name, v) ->
            match
                u.Cases
                |> List.tryPick (fun c -> c.Fields |> List.tryFind (fun f -> f.Name = name))
            with
            | Some f ->
                match encodedAt idl f.Type v with
                | Ok j -> Ok(name, f.Type, j)
                | Error m ->
                    Error(
                        CodegenError.UnsupportedConstruct(
                            sprintf "the synthesised member '%s' of union '%s' case '%s'" name u.Name k.Case,
                            sprintf "a synthesised member is written at a value of its type (%s)" m,
                            "declare a value the member's type admits"
                        )
                    )
            | None ->
                Error(
                    CodegenError.UnsupportedConstruct(
                        sprintf "the synthesised member '%s' of union '%s' case '%s'" name u.Name k.Case,
                        "a synthesised member is another case's member",
                        "name a member another case declares"
                    )
                ))
        |> sequenceR
