namespace Fuaran.Core.Idl

open Fuaran.Core

/// The schema-driven encoder: an authored `IdlValue`, validated against the IDL,
/// becomes a canonical `JVal`; `Canonical.write Rendering.CrossHost` then gives the wire bytes.
module Encode =

    /// [[Canonical.typed]] under the DECLARED discriminator key (Revision 108) — the
    /// default key reproduces `Canonical.typed` byte-for-byte.
    let private typedWith (key: string) (tag: string) (fields: (string * JVal) list) : JVal =
        JObj((key, JStr tag) :: fields)

    let private provided (name: string) (fields: (string * IdlValue) list) =
        fields |> List.tryFind (fun (n, _) -> n = name) |> Option.map snd

    /// Revision 292 — a verbatim JSON value (a `json` slot, or a hosted slot carried as one)
    /// holding a NON-FINITE float has no canonical rendering of its own: `Canonical.write Rendering.CrossHost`
    /// spells it as the quoted token, the bytes of the STRING `"NaN"`, and nothing at a
    /// verbatim slot can tell a reader it was a number. A `float` slot is different — its
    /// type says how to read the token back (WIRE_FORMAT §7) — so the refusal is made here,
    /// at the slots where the token aliases, and never at a typed float.
    let private verbatim (j: JVal) : Result<JVal, string> =
        match Json.firstNonFinite j with
        | Some(path, tok) ->
            Error(
                "non-finite float has no canonical rendering of its own inside a verbatim json value: "
                + tok
                + " at "
                + path
            )
        | None -> Ok j

    /// The named rendering the vocabulary's declared key order selects (Revision 520):
    /// `Rendering.CrossHost` (Ordinal-sorted) by default, `Rendering.Declared` under
    /// `KeyOrder.Declared` — where the encoder's own construction order (discriminator, id,
    /// declared fields) is normative.
    let private rendering (idl: Idl) : Rendering =
        match idl.Wire.KeyOrder with
        | KeyOrder.Sorted -> Rendering.CrossHost
        | KeyOrder.Declared -> Rendering.Declared

    /// Whether two encoded values are one canonical value under the vocabulary's declared
    /// key order — the omit-at-default test's notion of equality (Revision 292).
    let private sameCanonical (idl: Idl) (a: JVal) (b: JVal) : bool =
        Canonical.write (rendering idl) a = Canonical.write (rendering idl) b

    /// Revision 639 (D251) — items in CANONICAL ORDER: ascending by their keys' canonical texts compared
    /// by code point ([[ScalarText.compare]]), a key written twice refused by name. Each item is its
    /// key (an element, or a map entry's key) with what is written for it.
    let private inCanonicalOrder (what: string) (items: (JVal * JVal) list) : Result<JVal list, string> =
        let keyed =
            items
            |> List.map (fun (k, item) -> Canonical.write Rendering.CrossHost k, item)
            |> List.sortWith (fun (a, _) (b, _) -> ScalarText.compare a b)

        match keyed |> List.pairwise |> List.tryFind (fun ((a, _), (b, _)) -> a = b) with
        | Some((a, _), _) -> Error(sprintf "duplicate %s %s" what a)
        | None -> Ok(keyed |> List.map snd)

    /// The refusal of a reference that applies a union or a record to another number of type
    /// arguments than it declares parameters: one sentence for both (Revision 732).
    let private arity (what: string) (name: string) (args: IdlType list) (pars: string list) : Result<'T, string> =
        Error(sprintf "%s '%s' given %d type args, expects %d" what name (List.length args) (List.length pars))

    /// The refusal of a type variable the encoder meets unbound: the one sentence, so a caller
    /// that binds a parameter to a type cut short (Revision 732, the declaration check's classes) can
    /// tell the encoder reaching the cut from the value not fitting what lies above it.
    let internal unsubstituted (variable: string) : string =
        sprintf "unsubstituted type variable '%s'" variable

    let rec private encodeValue (idl: Idl) (t: IdlType) (v: IdlValue) : Result<JVal, string> =
        // Revision 513 — the type's wire form is decided once, by [[WireForm.ofType]]; this arm list only
        // writes it.
        match WireForm.ofType idl t, v with
        | WireForm.Str, VStr s -> Ok(JStr s)
        | WireForm.Int, VInt i -> Ok(JInt i)
        | WireForm.Bool, VBool b -> Ok(JBool b)
        | WireForm.Float, VFloat f -> Ok(JFloat f)
        | WireForm.Float, VInt i -> Ok(JFloat(float i))
        // `VEnum` carries the WIRE string, exactly as `VUnion` carries the wire `$type` tag — so an
        // enum that declares a case↔wire mapping is checked against its wire strings here, and only
        // the F# emitter maps back. A union whose tag-naming rule derives its tags (Revision 550) is
        // the same: its value names the case by the derived tag, and only the F# emitter maps back.
        | WireForm.Enum e, VEnum case when List.contains case e.WireCases -> Ok(JStr case)
        | WireForm.Enum e, VEnum case -> Error(sprintf "enum '%s' has no case '%s'" e.Name case)
        | WireForm.Undeclared(Undeclared.Enum name), VEnum _ -> Error(sprintf "unknown enum '%s'" name)
        | WireForm.Union u, VUnion(tag, fields) ->
            match u.Binding, u.Decl.CaseByWireTag tag with
            | None, _ -> arity "union" u.Name u.Args u.Decl.Params
            | Some _, None -> Error(sprintf "union '%s' has no case '%s'" u.Name tag)
            | Some binding, Some c ->
                let caseFields = WireForm.caseFields binding c

                match u.Transparent with
                | Some ttag when ttag = c.Tag ->
                    // Transparent case (the declared one): emit the single field's value bare.
                    match caseFields with
                    | [ single ] ->
                        match provided single.Name fields with
                        | Some v -> encodeValue idl single.Type v
                        | (None | Some VAbsent) ->
                            Error(sprintf "transparent union '%s' case '%s' missing field '%s'" u.Name tag single.Name)
                    | _ -> Error(sprintf "transparent union case '%s' must have exactly one field" tag)
                | _ ->
                    match u.Decl.KeyedCase c.Tag with
                    | Some keyed -> encodeKeyed idl u.Decl keyed caseFields fields
                    | None ->
                        encodeFields idl caseFields fields
                        |> Result.map (typedWith idl.Wire.Discriminator tag)
        | WireForm.Undeclared(Undeclared.Union(name, _)), VUnion _ -> Error(sprintf "unknown union '%s'" name)
        | WireForm.Unbound v, _ -> Error(unsubstituted v)
        | WireForm.Sentinel(value, wire), v when v = value -> Ok(JStr wire)
        // ref-676 — verbatim passthrough. Emitting the `JVal` unchanged is what keeps the bytes
        // canonical: `Canonical.write Rendering.CrossHost` already sorts keys Ordinal, escapes per rule 6 and lays floats
        // out per rule 5, so a passthrough inherits all three instead of re-implementing them. A
        // hosted slot's content is the host codec's business, carried the same way (see
        // [[HostedCodec]]); a declared wire form (Revision 252) is checked on DECODE, the direction a
        // document arrives from.
        | (WireForm.Verbatim | WireForm.Hosted _), VJson j -> verbatim j
        // Revision 732 — a record's fields are read at the reference's instantiation, as a case's are.
        | WireForm.Record r, VRecord fields ->
            match r.Binding with
            | None -> arity "record" r.Name r.Args r.Decl.Params
            | Some binding ->
                encodeFields idl (WireForm.recordFields binding r.Decl) fields
                |> Result.map JObj
        | WireForm.Undeclared(Undeclared.Record(name, _)), VRecord _ -> Error(sprintf "unknown record '%s'" name)
        | WireForm.Map vt, VMap entries ->
            let rec go acc =
                function
                | [] -> Ok(JObj(List.rev acc))
                | (k, v) :: rest ->
                    match encodeValue idl vt v with
                    | Ok j -> go ((k, j) :: acc) rest
                    | Error m -> Error m

            // Revision 111 — a map has no DECLARED order, so its entries are
            // Ordinal-sorted at encode: a no-op under `Sorted` rendering, and
            // what keeps `Declared`-order canonical form deterministic. A key
            // the entries carry twice is refused by [[render]] (Revision 495).
            go
                []
                (entries
                 |> List.sortWith (fun (a, _) (b, _) -> System.String.CompareOrdinal(a, b)))
        | WireForm.Node, VNode(id, kindTag, fields) -> encodeNode idl id kindTag fields
        // ref-698 — the enveloped form, at ANY depth: a nested child carries its
        // envelope through exactly this arm, so the sweep is not root-only.
        | WireForm.Node, VNodeEnv(id, envelope, kindTag, fields) -> encodeNodeEnv idl id envelope kindTag fields
        // A bare kind and an op are both `$type`-tagged objects with named fields —
        // structurally what a union case is — so `VUnion` carries them, and the wire
        // difference is only which vocabulary the tag resolves against.
        | WireForm.Kind, VUnion(tag, fields) ->
            match IdlLookup.tryKind idl tag with
            | None -> Error(sprintf "unknown kind '%s'" tag)
            | Some k ->
                encodeFields idl k.Fields fields
                |> Result.map (typedWith idl.Wire.Discriminator tag)
        | WireForm.Op, VUnion(tag, fields) ->
            match idl.Ops |> List.tryFind (fun o -> o.Tag = tag) with
            | None -> Error(sprintf "unknown op '%s'" tag)
            | Some o ->
                encodeFields idl o.Fields fields
                |> Result.map (typedWith idl.Wire.Discriminator tag)
        | WireForm.List inner, VList xs ->
            let rec go acc =
                function
                | [] -> Ok(JArr(List.rev acc))
                | x :: rest ->
                    match encodeValue idl inner x with
                    | Ok j -> go (j :: acc) rest
                    | Error m -> Error m

            go [] xs
        // Revision 639 (D251) — the wider data universe. A string-borne scalar is authored as its one
        // canonical spelling, so the encoder checks it and never normalises: a value has one text.
        | WireForm.Text scalar, VStr s when ScalarText.admits scalar s -> Ok(JStr s)
        | WireForm.Text scalar, VStr s ->
            Error(sprintf "'%s' is not the canonical spelling of a %s" s (ScalarText.name scalar))
        | WireForm.Tuple components, VList xs when List.length xs = List.length components ->
            encodeAll idl (List.zip components xs) |> Result.map JArr
        | WireForm.Tuple components, VList xs ->
            Error(sprintf "a tuple of %d components given %d items" (List.length components) (List.length xs))
        // A set and a keyed map are authored in any order; the encoder writes them in canonical order
        // and refuses a repeated element or key, so two equal values give one byte string.
        | WireForm.Set element, VList xs ->
            encodeAll idl (xs |> List.map (fun x -> element, x))
            |> Result.bind (fun js -> inCanonicalOrder "set element" (js |> List.map (fun j -> j, j)))
            |> Result.map JArr
        | WireForm.KeyedMap(key, value), VList pairs ->
            let rec go acc =
                function
                | [] -> Ok(List.rev acc)
                | VList [ k; v ] :: rest ->
                    match encodeValue idl key k, encodeValue idl value v with
                    | Ok kj, Ok vj -> go ((kj, JArr [ kj; vj ]) :: acc) rest
                    | Error m, _
                    | _, Error m -> Error m
                | _ -> Error "a keyed map entry is a two-item list, its key then its value"

            go [] pairs |> Result.bind (inCanonicalOrder "keyed map key") |> Result.map JArr
        | _, VAbsent -> Error "absent value reached the encoder (should be omitted at the field level)"
        // Revision 732 — the type is printed in full up to [[Instantiations.spelledLimit]] nodes and
        // abbreviated past them: a type an instantiation's argument grew can hold far more nodes
        // than its text could, and the refusal still names it.
        | _ when Instantiations.holdsAtMost Instantiations.spelledLimit t ->
            Error(sprintf "authored value does not match IDL type %A" t)
        | _ -> Error(sprintf "authored value does not match IDL type %s" (Instantiations.spellAbbreviated t))

    /// Each value at its type, in order (Revision 639).
    and private encodeAll (idl: Idl) (typed: (IdlType * IdlValue) list) : Result<JVal list, string> =
        let rec go acc =
            function
            | [] -> Ok(List.rev acc)
            | (t, v) :: rest ->
                match encodeValue idl t v with
                | Ok j -> go (j :: acc) rest
                | Error m -> Error m

        go [] typed

    /// Revision 474 — a presence-keyed case's members as an object: its own members and the members it
    /// synthesises, in the union's roster order ([[WireForm.keyedRoster]]). The object is never on
    /// the wire as such — [[encodeFields]] lays its members onto the object holding the union.
    and private encodeKeyed
        (idl: Idl)
        (u: IdlUnion)
        (keyed: KeyedCase)
        (caseFields: IdlField list)
        (authored: (string * IdlValue) list)
        : Result<JVal, string> =
        encodeFields idl caseFields authored
        |> Result.bind (fun own ->
            let synthesised =
                keyed.Synthesised
                |> List.map (fun (name, v) ->
                    match
                        u.Cases
                        |> List.tryPick (fun c -> c.Fields |> List.tryFind (fun f -> f.Name = name))
                    with
                    | Some f -> encodeValue idl f.Type v |> Result.map (fun j -> name, j)
                    | None -> Error(sprintf "union '%s' synthesises '%s', which no case declares" u.Name name))

            match
                synthesised
                |> List.tryPick (fun r ->
                    match r with
                    | Error m -> Some m
                    | Ok _ -> None)
            with
            | Some m -> Error m
            | None ->
                let all = own @ (synthesised |> List.choose Result.toOption)

                WireForm.keyedRoster u
                |> List.choose (fun n -> all |> List.tryFind (fun (k, _) -> k = n))
                |> JObj
                |> Ok)

    and private encodeFields
        (idl: Idl)
        (fields: IdlField list)
        (authored: (string * IdlValue) list)
        : Result<(string * JVal) list, string> =
        let known = fields |> List.map _.Name |> Set.ofList

        let extra =
            authored |> List.filter (fun (n, v) -> v <> VAbsent && not (known.Contains n))

        if not (List.isEmpty extra) then
            Error(sprintf "authored fields not in IDL: %s" (extra |> List.map fst |> String.concat ", "))
        else
            let rec go acc =
                function
                | [] -> Ok(List.rev acc)
                | (f: IdlField) :: rest ->
                    match provided f.Name authored, f.Opt with
                    | _, HostOnly -> go acc rest
                    // Revision 474 — an inline record or a presence-keyed union: its members are this
                    // object's, laid out where the field is declared.
                    | Some v, _ when WireForm.isInline idl f.Type && v <> VAbsent ->
                        match encodeValue idl f.Type v with
                        | Ok(JObj members) -> go (List.rev members @ acc) rest
                        | Ok _ -> Error(sprintf "inline field '%s' did not encode to members" f.Name)
                        | Error m -> Error m
                    // Revision 539 — a member whose presence condition fails carries no meaning, so the
                    // canonical form omits it whatever it holds ([[WireForm.holdsAuthored]]).
                    | _, _ when
                        f.Presence
                        |> Option.exists (fun c -> not (WireForm.holdsAuthored fields f.Name c authored))
                        ->
                        go acc rest
                    | (None | Some VAbsent), (Optional | OmitDefault _) -> go acc rest
                    | (None | Some VAbsent), Required -> Error(sprintf "required field '%s' is absent" f.Name)
                    // omit-at-default: a present value equal to the field's identity default
                    // emits nothing ([[atDefault]]); comparing the terms gave one value two
                    // encodings, present under one spelling and omitted under the other.
                    | Some v, OmitDefault d ->
                        match encodeValue idl f.Type v with
                        | Error m -> Error m
                        | Ok j ->
                            if atDefault idl f.Type d v j then
                                go acc rest
                            else
                                go ((f.Name, j) :: acc) rest
                    | Some v, _ ->
                        match encodeValue idl f.Type v with
                        | Ok j -> go ((f.Name, j) :: acc) rest
                        | Error m -> Error m

            go [] fields

    /// The omit-at-default test: whether `v`, encoded as `j`, is the default `d` of a slot of type `t`.
    /// Equal IN THE SLOT'S VALUE SPACE (Revision 292), not as authored terms: `VInt 2` and `VFloat 2.0` at
    /// a float slot are one value with one encoding. The declaration check asks it too (Revision 723).
    and internal atDefault (idl: Idl) (t: IdlType) (d: IdlValue) (v: IdlValue) (j: JVal) : bool =
        v = d
        || (match encodeValue idl t d with
            | Ok jd -> sameCanonical idl j jd
            | Error _ -> false)

    /// A node with no envelope as its `JVal`, laid out by the declared [[NodeEnvelopeShape]] —
    /// the tree, not the bytes: [[encode]] adds the declared key order and the refusal of an
    /// ill-formed string. An unknown kind tag, a field the kind does not declare, or an absent
    /// `Required` field is an `Error` naming it.
    and encodeNode (idl: Idl) (id: string) (kindTag: string) (fields: (string * IdlValue) list) : Result<JVal, string> =
        match IdlLookup.tryKind idl kindTag with
        | None -> Error(sprintf "unknown kind '%s'" kindTag)
        | Some k ->
            encodeFields idl k.Fields fields
            |> Result.map (fun fs ->
                // Revision 109 — the declared node envelope shape. Nested is the
                // default and byte-identical to the pre-declarable emission; flat
                // puts the tag, the id and the kind fields in ONE object (key
                // order is irrelevant — `Canonical.write Rendering.CrossHost` sorts Ordinal).
                match idl.Wire.NodeEnvelope with
                | NodeEnvelopeShape.NestedKind ->
                    JObj [ "id", JStr id; "kind", typedWith idl.Wire.Discriminator kindTag fs ]
                | NodeEnvelopeShape.FlatKind -> JObj((idl.Wire.Discriminator, JStr kindTag) :: ("id", JStr id) :: fs))

    /// The enveloped partner of [[encodeNode]] (ref-698) — `id` + `kind` + the
    /// declared node envelope. The envelope rides the SAME [[encodeFields]] the kind
    /// fields ride, so `Optional`-absent, `OmitDefault`-at-default and `HostOnly`
    /// behave identically on a node field and on a kind field; that shared path is
    /// the whole reason the generated hosts and the interpreter can be expected to
    /// agree. Key order is irrelevant — `Canonical.write Rendering.CrossHost` sorts Ordinal.
    and internal encodeNodeEnv
        (idl: Idl)
        (id: string)
        (envelope: (string * IdlValue) list)
        (kindTag: string)
        (fields: (string * IdlValue) list)
        : Result<JVal, string> =
        match IdlLookup.tryKind idl kindTag with
        | None -> Error(sprintf "unknown kind '%s'" kindTag)
        | Some k ->
            match encodeFields idl k.Fields fields with
            | Error m -> Error m
            | Ok kindFs ->
                match encodeFields idl idl.NodeFields envelope with
                | Error m -> Error(sprintf "node envelope: %s" m)
                | Ok envFs ->
                    match idl.Wire.NodeEnvelope with
                    | NodeEnvelopeShape.NestedKind ->
                        Ok(
                            JObj(
                                ("id", JStr id)
                                :: ("kind", typedWith idl.Wire.Discriminator kindTag kindFs)
                                :: envFs
                            )
                        )
                    // Flat: envelope and kind fields share the node object — the
                    // collision [[Declare.wireShapeErrors]] refuses at declaration.
                    // Discriminator first, then id, kind fields, envelope: the
                    // Revision 111 declared order (irrelevant under Sorted rendering).
                    | NodeEnvelopeShape.FlatKind ->
                        Ok(JObj((idl.Wire.Discriminator, JStr kindTag) :: ("id", JStr id) :: (kindFs @ envFs)))

    /// A value of `t` as its canonical `JVal` — what the sampler draws a hosted slot's
    /// declared wire form through (Revision 252), so the drawn JSON is exactly what the
    /// interpreter would write for that type.
    let internal valueJson (idl: Idl) (t: IdlType) (v: IdlValue) : Result<JVal, string> = encodeValue idl t v

    /// The declared canonical renderer (Revision 111) — [[rendering]], GUARDED (Revision 292; THE guard
    /// since Revision 520, `Json.firstRenderFault`, in its one sentence): an ill-formed string (a
    /// lone surrogate has no UTF-8 encoding, so its bytes would be some other string's, and the
    /// parser refuses them on read) and a repeated member name (Revision 495: a `map` value is an
    /// entry list, so it can carry one key twice, and a verbatim `json` value can too; written as
    /// it stands, either is text `Decode.decode` refuses, the decode-rejects corpus's
    /// `repeated-member` row) are refused, named and at their path, so `decode (encode v)` is
    /// defined on every value `encode` accepts. Non-finite floats are NOT refused here: at a
    /// `float` slot the quoted token is WIRE_FORMAT §7's spelling, which the slot's type reads
    /// back, and inside a verbatim value [[verbatim]] has already refused it with its path.
    let private render (idl: Idl) (j: JVal) : Result<string, string> =
        match Json.firstRenderFault true j with
        | Some f -> Error(RenderFault.describe f)
        | None -> Ok(Canonical.write (rendering idl) j)

    /// A value of `t` through the GUARDED renderer (Revision 520) — what `Declare.errors` checks a
    /// declared default against, so a default this encoder would refuse to write (a map carrying
    /// one key twice, an ill-formed string) is refused at its declaration, not at the first
    /// `encode` that meets it.
    let internal renderValue (idl: Idl) (t: IdlType) (v: IdlValue) : Result<string, string> =
        encodeValue idl t v |> Result.bind (render idl)


    /// Encode an authored node to canonical wire JSON — byte-identical to the UI host.
    let encode (idl: Idl) (v: IdlValue) : Result<string, string> =
        match v with
        | VNode(id, kindTag, fields) -> encodeNode idl id kindTag fields |> Result.bind (render idl)
        | VNodeEnv(id, envelope, kindTag, fields) ->
            encodeNodeEnv idl id envelope kindTag fields |> Result.bind (render idl)
        | _ -> Error "top-level authored value must be a node"

    /// Encode an authored TREE OP to canonical wire JSON (ref-703) — the wire's
    /// second root. Separate from [[encode]] rather than folded into it: the two
    /// roots are distinguishable on the wire (a node carries `id` + `kind`, an op a
    /// top-level `$type`), but which one a caller MEANT is not the codec's guess to
    /// make. The schema states the same thing as `oneOf`.
    let encodeOp (idl: Idl) (v: IdlValue) : Result<string, string> =
        encodeValue idl TOp v |> Result.bind (render idl)
