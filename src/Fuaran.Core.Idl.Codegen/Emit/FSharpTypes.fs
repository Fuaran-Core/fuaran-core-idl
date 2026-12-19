namespace Fuaran.Core.Idl.Emit

open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Emit.Core
open Fuaran.Core.Idl.Emit.Annotations

/// Revision 293 — the ONE F# type emitter: fields, union cases, the wire-equality members, the
/// `RequireQualifiedAccess` enums and the recursion group every other declaration joins.
module internal FSharpTypes =

    /// A member's comment lines, each line-terminated, as they print ahead of its declaration.
    let private docPrefix (lines: string list) =
        lines |> List.map (fun l -> l + "\n") |> String.concat ""

    /// A record or spec field under its comment block: the support doc `supportDoc` (printed at
    /// the field's indent, [[supportAt]]) and the authored annotation lines in the mode it sets
    /// ([[memberDocLines]], Revision 713).
    let fsFieldUnder (supportDoc: string option) (msg: Set<string>) (f: IdlField) : Result<string, CodegenError> =
        let fsType = fsTypeIn msg

        let tyR =
            match f.Opt with
            | Optional -> fsType f.Type |> Result.map (fun s -> s + " option")
            // OmitDefault fields always carry a value (the default is restored on
            // absence at decode) — a non-option field, like Required. HostOnly takes
            // the declared type verbatim: its `TFn` signature already says whether it
            // is an option (`Motion option`) or a bare value (`'Msg`).
            | Required
            | HostOnly
            | OmitDefault _ -> fsType f.Type

        // Revision 113 — a record field's attribute sits on its own line above it.
        let prefix =
            memberDocLines "      " supportDoc f.Annotations
            @ (obsoleteAttr f.Annotations
               |> Option.map (fun a -> "      " + a)
               |> Option.toList)
            |> docPrefix

        tyR |> Result.map (fun ty -> prefix + sprintf "      %s: %s" (pascal f.Name) ty)

    /// Revision 119 — an enum case takes its annotations exactly where a UNION case takes
    /// them: the doc block above the bar, the single attribute INLINE after it, which is
    /// where F# accepts an attribute on a DU case. An unannotated enum emits the line it
    /// always did. `supportDoc` is the case's support doc, printed at the case's indent.
    let enumCaseDecl (supportDoc: string option) (e: IdlEnum) (case: string) =
        let a = e.AnnotationsOf case

        let docs = memberDocLines "    " supportDoc a |> docPrefix

        let attr =
            match obsoleteAttr a with
            | Some x -> x + " "
            | None -> ""

        docs + "    | " + attr + case

    /// A union case under its support doc `supportDoc` (printed at the case's indent) and its
    /// authored annotation lines.
    let unionCaseDecl (msg: Set<string>) (supportDoc: string option) (c: IdlUnionCase) : Result<string, CodegenError> =
        let fsType = fsTypeIn msg

        let fieldDecl (f: IdlField) =
            let tyR =
                match f.Opt with
                | Optional -> fsType f.Type |> Result.map (fun s -> s + " option")
                | Required
                | HostOnly
                | OmitDefault _ -> fsType f.Type

            tyR |> Result.map (sprintf "%s: %s" (ident f.Name))

        // Revision 550 — a case-level host codec's case carries the HOST payload, its fields as the
        // codec's tuple type states them; the case's IDL fields are its wire members.
        (match c.Hosted with
         | Some h -> Ok(if h.FSharp.Trim() = "unit" then "" else h.FSharp)
         | None -> c.Fields |> List.map fieldDecl |> concatR " * ")
        |> Result.map (fun fields ->
            let body =
                if fields = "" then
                    c.Tag
                else
                    sprintf "%s of %s" c.Tag fields

            // Revision 113 — a union case's attribute sits INLINE after the bar
            // (`| [<Obsolete(...)>] Tag of ...`), which is where F# accepts it; the doc
            // block sits above the bar, like any other.
            let docs = memberDocLines "    " supportDoc c.Annotations |> docPrefix

            let attr =
                match obsoleteAttr c.Annotations with
                | Some a -> a + " "
                | None -> ""

            docs + "    | " + attr + body)

    /// Emit F# type declarations (enums, value-unions, per-kind spec records) from the IDL.
    ///
    /// **Revision 195 — this returns a `Result` where it used to return a bare `string`.** The
    /// type emitter can meet an IDL construct it does not emit (an op-vocabulary slot in a
    /// field type), and answering that by throwing made the one leg of the generator
    /// whose channel was a plain string the one leg whose refusal was an exception. It is the
    /// same [[CodegenError]] every other emitter already returned; the change is BREAKING for
    /// a caller that consumed the string directly, and `Result.defaultWith` over
    /// [[CodegenError.describe]] is the one-line adaptation for a caller that would rather
    /// keep failing loudly.
    /// Revision 252 — the custom-equality members for a qualifying declaration (see
    /// `Decl.EqualityCapable`): `Equals` and `GetHashCode` over its WIRE fields, in declared
    /// order. `typeName` is the generated type, `wireFields` the fields' F# names.
    let wireEqualityMembers (typeName: string) (wireFields: string list) : string =
        let equals =
            match wireFields with
            | [] -> "true"
            | fs -> fs |> List.map (fun n -> sprintf "this.%s = o.%s" n n) |> String.concat " && "

        let hashed =
            match wireFields with
            | [] -> "0"
            | [ n ] -> sprintf "hash this.%s" n
            | fs -> "hash (" + (fs |> List.map (fun n -> "this." + n) |> String.concat ", ") + ")"

        sprintf
            "\n    // Revision 252 — wire equality: a host-only field is not on the wire, so it takes no part.\n    override this.Equals(other: obj) =\n        match other with\n        | :? %s as o -> %s\n        | _ -> false\n\n    override this.GetHashCode() = %s"
            typeName
            equals
            hashed

    /// A closed string set as a `[<RequireQualifiedAccess>]` union, with its declared docs.
    let rqaEnum (doc: string -> string -> string) (e: IdlEnum) =
        // ref-945 — declared docs on the enum type and its cases.
        // Revision 119 — a case's declared ANNOTATIONS follow, in the same two places a
        // union case takes them: doc lines above the bar, the single attribute inline
        // after it. An unannotated enum emits exactly the lines it always did.
        let cases =
            e.Cases
            |> List.map (fun c -> enumCaseDecl (supportAt (doc ("case:" + e.Name + "." + c) "    ")) e c)
            |> String.concat "\n"

        // Revision 542 — the enum's OWN annotations, after the support doc (the
        // [[memberDocLines]] precedence) and ahead of the attributes; empty for an enum
        // that says nothing, so its emission is the lines it always was.
        let annotated =
            memberDocLines "" (supportAt (doc ("type:" + e.Name) "")) e.Annotations
            @ (obsoleteAttr e.Annotations |> Option.toList)
            |> docPrefix

        annotated
        + "[<RequireQualifiedAccess>]\n"
        + sprintf "type %s =\n%s" e.Name cases

    /// Revision 749 (D309) — the types the generated MODULE names from its opened namespaces (Core's and
    /// FSharp.Core's), each at the number of type arguments it is written with. F# tells two types
    /// apart by name and arity, so a vocabulary type of one of these, at that arity, would shadow it
    /// and the module would not compile; at another arity (`Result<'T>`) it compiles, and is not
    /// refused. The one list: a test scans a generated module for the types it names and holds them here.
    let referencedTypes: (string * int) list =
        [ "JVal", 0
          "DecodeError", 0
          "DecodeCode", 0
          "PathSegment", 0
          "Defect", 1
          "NodeWitness", 2
          "Result", 2
          "Map", 2
          "Set", 1 ]

    /// Revision 749 (D309) — the types only the DERIVED module names (its keyed positions' witness), held
    /// as [[referencedTypes]] is; the module without that derivation names none of them.
    let derivedReferencedTypes: (string * int) list = [ "KeyedWitness", 2 ]

    /// Revision 749 (D309) — the encoders the module's helpers define under the name it gives a vocabulary
    /// type's encoder (`enc<Name>`), by `<Name>`, each with whether only the wider-data helpers define
    /// it (`encFloat` is in every module): a vocabulary type of one of these names would shadow it, or
    /// define it twice, at any arity, wherever it is emitted.
    let helperCodecNames: (string * bool) list =
        [ "Float", false
          "Bytes", true
          "Int64", true
          "KeyedMap", true
          "Ordered", true
          "Set", true ]

    let private vocabularyTypes (decl: Decl) : (string * int) list =
        let arity (name: string) (ps: string list) =
            ps.Length + (if decl.Msg.Contains name then 1 else 0)

        (decl.Enums |> List.map (fun e -> e.Name, 0))
        @ (decl.Unions |> List.map (fun u -> u.Name, arity u.Name u.Params))
        @ (decl.Records |> List.map (fun r -> r.Name, arity r.Name r.Params))

    let private refusedTwice (why: string) (filed: (string * string) list) : Result<unit, CodegenError> =
        match Decl.filedTwice filed with
        | Some(_, first, second) ->
            Error(
                CodegenError.UnsupportedConstruct(
                    sprintf "%s in the F# module beside %s" second first,
                    why,
                    "rename the type"
                )
            )
        | None -> Ok()

    /// Revision 749 (D309) — the first type the F# backend would declare twice, or declare over one it
    /// references: the vocabulary's types beside `own`, each `(name, arity, what)` (the backend's own
    /// declarations, and the types it references). Refused by name, as the TypeScript declarations are.
    let declaredTwice (decl: Decl) (own: (string * int * string) list) : Result<unit, CodegenError> =
        own
        @ (vocabularyTypes decl
           |> List.map (fun (n, a) -> n, a, sprintf "a vocabulary type named '%s'" n))
        |> List.map (fun (n, a, what) -> sprintf "%s`%d" n a, what)
        |> refusedTwice "the module declares or names a type of that name and arity"

    /// Revision 749 (D309) — a vocabulary type whose encoder would take the name of a function the
    /// module's helpers define ([[helperCodecNames]]; the wider-data ones where `wider`): refused by name.
    let codecNamedTwice (decl: Decl) (wider: bool) : Result<unit, CodegenError> =
        (helperCodecNames
         |> List.filter (fun (_, onlyWider) -> wider || not onlyWider)
         |> List.map (fun (n, onlyWider) ->
             n,
             sprintf
                 "the function 'enc%s' the module's %s define"
                 n
                 (if onlyWider then "wider-data helpers" else "helpers")))
        @ (vocabularyTypes decl
           |> List.map (fun (n, _) -> n, sprintf "a vocabulary type named '%s'" n))
        |> refusedTwice "the module names a type's encoder after the type, and one of that name is defined"

    /// Revision 749 — the types [[typeGroup]] declares beside the vocabulary's: a spec per kind, and
    /// `NodeKind` and `Node` when there is a kind.
    let ownTypes (decl: Decl) : (string * int * string) list =
        let arity (name: string) = if decl.Msg.Contains name then 1 else 0

        if List.isEmpty decl.Kinds then
            []
        else
            [ "Node", arity "Node", "the module's own type 'Node'"
              "NodeKind", arity "NodeKind", "the module's own type 'NodeKind'" ]
            @ (decl.Kinds
               |> List.map (fun k ->
                   let n = k.Tag + "Spec"
                   n, arity n, sprintf "the spec '%s' of the kind '%s'" n k.Tag))

    /// Revision 293 — THE ONE TYPE EMITTER. Value-unions, non-discriminated records, per-kind specs,
    /// `NodeKind` and `Node` as one `type … and …` recursion group, with each member's support doc,
    /// authored annotations, wire-equality members and (for a projected kind) the projection's
    /// record body. `fsharpModuleWith` renders it inside the module; `fsharpTypes` is its
    /// projection with no declared support. `doc` / `docOpt` are the support-doc lookups.
    let typeGroup
        (doc: string -> string -> string)
        (docOpt: string -> string option)
        (typeSplice: string option)
        (decl: Decl)
        : Result<string, CodegenError> =
        let idl, kinds, unions, records = decl.Idl, decl.Kinds, decl.Unions, decl.Records
        let projections = decl.Projections
        let msg = decl.Msg
        let nodeArgs = declParams msg "Node" []
        let kindArgs = declParams msg "NodeKind" []

        // Revision 542 — a union's or record's comment slot: its support doc, then its OWN
        // annotation lines ([[memberDocLines]]), or `None` when it has neither — so an
        // unannotated declaration's slot is exactly the support lookup it always was.
        let typeComment (name: string) (a: Annotations) =
            match memberDocLines "" (docOpt ("type:" + name)) a with
            | [] -> None
            | lines -> Some(String.concat "\n" lines)

        let unionBody (u: IdlUnion) =
            u.Cases
            |> List.map (fun c -> unionCaseDecl msg (supportAt (doc ("case:" + u.Name + "." + c.Tag) "    ")) c)
            |> concatR "\n"
            |> Result.map (fun cases ->
                typeComment u.Name u.Annotations,
                "[<RequireQualifiedAccess>]" :: (obsoleteAttr u.Annotations |> Option.toList),
                sprintf "%s%s =\n%s" u.Name (declParams msg u.Name u.Params) cases)

        // ref-945 — field docs land above the field line, at field indent.
        let fieldDecls (owner: string) (fields: IdlField list) =
            fields
            |> List.map (fun f ->
                fsFieldUnder (supportAt (doc ("field:" + owner + "." + pascal f.Name) "      ")) msg f)
            |> concatR "\n"

        // Revision 252 — the declarations that take wire equality, and the attribute + members
        // each gets. Empty for every vocabulary without a host-only field.
        let wireEq = decl.EqualityCapable

        let eqAttr key =
            if Set.contains key wireEq then
                [ "[<CustomEquality; NoComparison>]" ]
            else
                []

        let eqMembers key typeName (fields: IdlField list) =
            if Set.contains key wireEq then
                wireEqualityMembers
                    typeName
                    (fields
                     |> List.filter (fun f -> f.Opt <> HostOnly)
                     |> List.map (fun f -> pascal f.Name))
            else
                ""

        // Revision 303 — a declaration with NO fields has no record form (F# refuses `{ }`, FS3863),
        // so it is the single-case marker type `R = | R`; [[Core.recordLit]] spells its value.
        // Revision 732 — `pars` is the declaration's own type parameters: a record's, none for a kind.
        let declBody (typeName: string) (pars: string list) (fields: IdlField list) (decls: string) =
            if List.isEmpty fields then
                sprintf "%s%s =\n    | %s" typeName (declParams msg typeName pars) typeName
            else
                sprintf "%s%s =\n    {\n%s\n    }" typeName (declParams msg typeName pars) decls

        let recordBody (r: IdlRecord) =
            fieldDecls r.Name r.Fields
            |> Result.map (fun fields ->
                typeComment r.Name r.Annotations,
                (obsoleteAttr r.Annotations |> Option.toList) @ eqAttr ("R:" + r.Name),
                declBody r.Name r.Params r.Fields fields
                + eqMembers ("R:" + r.Name) r.Name r.Fields)

        let specBody (k: IdlKind) =
            // Revision 119 — the kind's own declared annotations: the doc block joins
            // the category comment and any ref-945 declared doc above the
            // declaration, and the single `Obsolete` joins the attribute list, which
            // is what puts it in the position an `and`-joined member needs.
            // Revision 293 — the support doc ahead of the authored annotations: `memberDocLines`
            // is the one statement of that precedence.
            let comment =
                (fsCategoryComment k.Category)
                :: memberDocLines "" (docOpt ("type:" + k.Tag + "Spec")) k.Annotations
                |> String.concat "\n"
                |> Some

            let attrs = obsoleteAttr k.Annotations |> Option.toList

            // ref-945 — a projected kind's record body is the projection's, verbatim.
            match projections.TryFind k.Tag with
            | Some proj -> Ok(comment, attrs, proj.SpecDecl)
            | None ->
                fieldDecls (k.Tag + "Spec") k.Fields
                |> Result.map (fun fields ->
                    comment,
                    attrs @ eqAttr ("S:" + k.Tag),
                    declBody (k.Tag + "Spec") [] k.Fields fields
                    + eqMembers ("S:" + k.Tag) (k.Tag + "Spec") k.Fields)

        // Revision 705 — each case carries its kind's authored DOC, under its support block at
        // `case:NodeKind.<Tag>`. Only the doc: the notes and the `Obsolete` attribute stay on the
        // `<Kind>Spec` record, where they have always been, so marking a kind moves no case.
        let nodeKindBody =
            None,
            [ "[<RequireQualifiedAccess>]" ],
            "NodeKind"
            + declParams msg "NodeKind" []
            + " =\n"
            + (kinds
               |> List.map (fun k ->
                   docPrefix (
                       memberDocLines
                           "    "
                           (supportAt (doc ("case:NodeKind." + k.Tag) "    "))
                           { Fuaran.Core.Idl.Annotations.Empty with
                               Doc = k.Annotations.Doc }
                   )
                   + sprintf "    | %s of %sSpec%s" k.Tag k.Tag (declParams msg (k.Tag + "Spec") []))
               |> String.concat "\n")

        // ref-690 — `id` + `kind` + the declared envelope. Revision 705 — `Id` and `Kind` are not
        // declared fields, so their docs are the support blocks at `field:Node.Id` and
        // `field:Node.Kind`; an envelope field takes `field:Node.<Field>` as every record field
        // does. An IDL declaring no envelope and no node doc keeps the original one-liner.
        let nodeFieldDoc (name: string) =
            memberDocLines "      " (supportAt (doc ("field:Node." + name) "      ")) Fuaran.Core.Idl.Annotations.Empty

        let idDoc, kindDoc = nodeFieldDoc "Id", nodeFieldDoc "Kind"

        let nodeBody =
            if List.isEmpty idl.NodeFields && List.isEmpty idDoc && List.isEmpty kindDoc then
                Ok(None, [], sprintf "Node%s = { Id: string; Kind: NodeKind%s }" nodeArgs kindArgs)
            else
                fieldDecls "Node" idl.NodeFields
                |> Result.map (fun envelope ->
                    let fields =
                        docPrefix idDoc + "      Id: string"
                        :: docPrefix kindDoc + sprintf "      Kind: NodeKind%s" kindArgs
                        :: (if List.isEmpty idl.NodeFields then [] else [ envelope ])

                    // Revision 252 — a host-only ENVELOPE member takes the node's equality
                    // away exactly as a spec's does; the node then compares id, kind and
                    // its wire envelope.
                    let members =
                        if Set.contains "Node" wireEq then
                            wireEqualityMembers
                                "Node"
                                ("Id"
                                 :: "Kind"
                                 :: (idl.NodeFields
                                     |> List.filter (fun f -> f.Opt <> HostOnly)
                                     |> List.map (fun f -> pascal f.Name)))
                        else
                            ""

                    None,
                    eqAttr "Node",
                    sprintf "Node%s =\n    {\n%s\n    }" nodeArgs (String.concat "\n" fields)
                    + members)

        // (comment, attributes, keyword-less body). The first member leads with `type`
        // and carries its attributes on their own preceding lines; the rest are
        // `and`-joined and carry theirs inline after the `and`, which is where F#
        // accepts an attribute on a member of a recursive type group.
        //
        // A LIST since Revision 119 rather than the `requiresQualifiedAccess` flag it
        // was: a kind can now earn an `Obsolete` beside — or instead of — the
        // `RequireQualifiedAccess` the unions carry, and a boolean cannot say that.
        // `[]` and `[ "[<RequireQualifiedAccess>]" ]` reproduce the two shapes the
        // flag had, so every unannotated vocabulary's emission is byte-identical.
        // Revision 749 — a vocabulary with no kind has no node: `NodeKind` would be a union with no
        // case (FS0547), so the node layer is left out, and a slot that would hold a node is refused
        // by the resolution before this point.
        let nodeLayer =
            if List.isEmpty kinds then
                []
            else
                [ Ok nodeKindBody; nodeBody ]

        let rec namesNode (t: IdlType) =
            match t with
            | TNode
            | TKind -> true
            | TList i
            | TMap i
            | TSet i -> namesNode i
            | TKeyedMap(k, v) -> namesNode k || namesNode v
            | TTuple ts
            | TRecord(_, ts)
            | TUnion(_, ts) -> List.exists namesNode ts
            | _ -> false

        let nodeless =
            match
                (unions |> List.collect (fun u -> u.Cases |> List.collect _.Fields))
                @ (records |> List.collect _.Fields)
                |> List.tryFind (fun f -> List.isEmpty kinds && namesNode f.Type)
            with
            | Some f ->
                Error(
                    CodegenError.UnsupportedConstruct(
                        sprintf "the member '%s', a node or node kind, in a vocabulary that declares no kind" f.Name,
                        "with no kind there is no node type to hold",
                        "declare a kind, or hold no node"
                    )
                )
            | None -> Ok()

        let membersR =
            nodeless
            |> Result.bind (fun () -> declaredTwice decl (ownTypes decl))
            |> Result.bind (fun () ->
                (unions |> List.map unionBody)
                @ (records |> List.map recordBody)
                @ (kinds |> List.map specBody)
                @ nodeLayer
                |> sequenceR)

        let render i (comment: string option, attrs: string list, body: string) =
            let commentPrefix =
                match comment with
                | Some c -> c + "\n"
                | None -> ""

            let keyword =
                if i = 0 then
                    (attrs |> List.map (fun a -> a + "\n") |> String.concat "") + "type"
                else
                    "and" + (attrs |> List.map (fun a -> " " + a) |> String.concat "")

            commentPrefix + keyword + " " + body

        membersR
        |> Result.map (fun members ->
            let rendered = members |> List.mapi render |> String.concat "\n\n"

            // ref-945 — verbatim members appended to the SAME type-recursion group
            // (`and`-joined), so a spliced type may reference generated types freely.
            match typeSplice with
            | Some t -> rendered + "\n\n" + t
            | None -> rendered)

    /// The F# type declarations for a whole vocabulary — every enum, union, record and kind,
    /// plus `NodeKind` and `Node` — as the ONE type emitter renders them with no declared
    /// support (Revision 293). Before this phase a second, older emitter rendered the same
    /// declarations differently (no `RequireQualifiedAccess`, no records, no `Node`, no
    /// recursion group); there is one now, and this is its projection.
    let fsharpTypes (decl: Decl) : Result<string, CodegenError> =
        let noDoc (_: string) (_: string) = ""
        let noDocOpt (_: string) : string option = None
        let enums = decl.Enums |> List.map (rqaEnum noDoc) |> String.concat "\n\n"

        typeGroup noDoc noDocOpt None decl
        |> Result.map (fun group -> (if enums = "" then group else enums + "\n\n" + group) |> normalizeEol)
