namespace Fuaran.Core.Idl.Emit

open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Emit.Core
open Fuaran.Core.Idl.Emit.Annotations
open Fuaran.Core.Idl.Emit.FSharpDefaults

/// The TypeScript backend's declarations (`TypeScript` until the Revision 388 split along its banners).
/// The scaffold value emitter it held is the codec's one printer of a value since Revision 747
/// ([[TypeScriptCodec.typescriptValue]]).
module internal TypeScriptDeclarations =
    open TypeScriptCodec

    // -----------------------------------------------------------------------
    // Revision 252 — the module's type declarations, in the DECODER's shape.
    // -----------------------------------------------------------------------

    /// The name the declaration file gives a decode refusal (Revision 348).
    let internal refusalTypeName = "DecodeRefusal"

    /// Revision 348 — the decode refusal's declared shape: the object `decodeNode` answers with since
    /// Revision 337, `DecodeError.toJson`'s members — the code from the closed set (spelled as every
    /// host spells it, read off [[DecodeError.codes]] so a code added there is declared here), the
    /// path from the document root (a member key or an item index per step), what the position
    /// expected, and the sentence. One exported type, which every decode signature names.
    let private refusalDecl: string =
        "/** A decode refusal: what kind of fault, where (root-first steps: a member key or an item index), what the position admits, and a sentence. */\n"
        + "export type "
        + refusalTypeName
        + " = { code: "
        + (DecodeError.codes
           |> List.map (DecodeError.codeName >> SourceLit.tsString)
           |> String.concat " | ")
        + "; path: Array<string | number>; expected: string; message: string };"

    /// Revision 542 — a union's, record's or enum's OWN annotations as a JSDoc block above its
    /// `export type`: the authored doc first, then `@deprecated` / `@since` and the in-process
    /// note. A JSDoc tag is TRUE here, where it is not on a generated function (the argument
    /// at `tsAnnotationLines`): the declaration it sits on IS the vocabulary type. Each line is
    /// split and sanitised by [[SourceLit.tsCommentLines]], and a `*/` in authored text is
    /// broken so it cannot end the block. Empty for a type that says nothing, so an
    /// unannotated vocabulary's declarations are byte-identical.
    let internal tsTypeDocBlock (a: Annotations) : string =
        let text (s: string option) =
            s |> Option.map SourceLit.tsCommentLines |> Option.defaultValue []

        let lines =
            text a.Doc
            @ [ match a.Deprecated with
                | Some d ->
                    "@deprecated"
                    + (match said d.Replacement with
                       | Some r -> " Use `" + r + "` instead."
                       | None -> "")
                    + (match said d.Message with
                       | Some m -> " " + m
                       | None -> "")
                | None -> ()

                if a.InProcessOnly then
                    "In-process only: no wire projection, so a value of this type is lost across a wire boundary."

                match said a.Since with
                | Some v -> "@since " + v
                | None -> () ]
            |> List.collect SourceLit.tsCommentLines

        match lines with
        | [] -> ""
        | ls ->
            "/**\n"
            + (ls
               |> List.map (fun l -> if l = "" then " *" else " * " + l.Replace("*/", "*\\/"))
               |> String.concat "\n")
            + "\n */\n"

    /// `<A, B>` for a generic declaration's type parameters, or nothing for a declaration with none:
    /// what a generic union's and (Revision 732) a generic record's `export type` is declared with.
    let internal tsGeneric (ps: string list) : string =
        match ps with
        | [] -> ""
        | _ -> "<" + String.concat ", " ps + ">"

    /// The declared TypeScript type of an IDL type, as the declaration file spells it: a declared
    /// enum, record or union by its own name (a generic one applied to its arguments), a node as
    /// `Node`, and a sentinel, JSON or undeclared hosted slot as `unknown`. Shared by
    /// [[typescriptDeclarations]] and the derived members' declarations (Revision 381), so a member's
    /// type is spelled exactly as the file's own types are.
    let rec internal tsDeclType (t: IdlType) : Result<string, CodegenError> =
        match t with
        | TStr -> Ok "string"
        | TInt
        | TFloat -> Ok "number"
        | TBool -> Ok "boolean"
        | TEnum n
        | TRecord(n, [])
        | TUnion(n, []) -> Ok n
        | TRecord(n, args)
        | TUnion(n, args) ->
            args
            |> List.map tsDeclType
            |> concatR ", "
            |> Result.map (fun a -> n + "<" + a + ">")
        | TVar v -> Ok v
        | TNode -> Ok "Node"
        | TList inner -> tsDeclType inner |> Result.map (fun s -> "Array<" + s + ">")
        | TMap vt -> tsDeclType vt |> Result.map (fun s -> "{ [key: string]: " + s + " }")
        // A hosted slot that declares its wire form IS that type on this side.
        | THosted { Wire = Some w } -> tsDeclType w
        | TJson
        | THosted _
        | TClosure
        | TFn _
        | TOpaque -> Ok "unknown"
        | TKind
        | TOp -> Error(opVocabularySlot "the TypeScript declaration backend" t)
        // Revision 639 (D251) — the wider data universe: a 64-bit integer is a `bigint` (a `number` holds
        // an integer exactly only to 2^53), bytes a `Uint8Array`, the exact text-borne types their
        // canonical text, a tuple a tuple, and a set and a keyed map arrays in canonical order.
        | TInt64 -> Ok "bigint"
        | TDecimal
        | TTimeOfDay
        | TDuration -> Ok "string"
        | TBytes -> Ok "Uint8Array"
        | TTuple cs -> cs |> List.map tsDeclType |> concatR ", " |> Result.map (fun s -> "[" + s + "]")
        | TSet e -> tsDeclType e |> Result.map (fun s -> "Array<" + s + ">")
        | TKeyedMap(k, v) ->
            match tsDeclType k, tsDeclType v with
            | Ok ks, Ok vs -> Ok("Array<[" + ks + ", " + vs + "]>")
            | Error e, _
            | _, Error e -> Error e

    /// Revision 252 — TypeScript TYPE DECLARATIONS for the module [[typescriptModule]] emits
    /// over the same kinds: one declaration per enum, record, union and kind spec the
    /// module reaches, the `Node` type, and the signatures of `encodeNode` / `decodeNode`.
    /// Written beside the module (`generated.mjs` + `generated.d.mts`), it is what lets a
    /// TypeScript consumer's compiler catch a scaffolded value of the wrong shape — the
    /// module is untyped JavaScript, so nothing did.
    ///
    /// The types describe the DECODER's shape, which is the one the encoder reads: an
    /// omit-at-default member is present (not optional), an optional member is `?:`, a
    /// host-only member is `?:` (it is never on the wire), an enum is the union of its wire
    /// strings, and a sentinel, JSON or hosted slot is `unknown` (the TypeScript tier
    /// carries a hosted slot's JSON verbatim).
    ///
    /// Revision 348 — `decodeNode`'s refusal is declared as the object it is, the exported
    /// `DecodeRefusal` (it read `error: string` after Revision 337 made it an object), and a
    /// vocabulary type spelled like a name the file declares for itself (`Node`, `NodeKind`, a
    /// `<Kind>Spec`, `DecodeRefusal`) is refused as `UnsupportedConstruct` rather than declared
    /// twice.
    ///
    /// Revision 505 — this is the file UNSTAMPED, so a caller that adds to it (the derivations)
    /// stamps the text it actually emits; [[typescriptDeclarations]] is it under its [[Stamp]].
    let typescriptDeclarationsBody (decl: Decl) : Result<string, CodegenError> =
        // Revision 511 — the declaration graph is the resolution's.
        let idl, kinds, enums, unions, records =
            decl.Idl, decl.Kinds, decl.Enums, decl.Unions, decl.Records

        let disc = tsDiscKey idl.Wire.Discriminator
        let tsType = tsDeclType

        // Revision 747 — a host-only member not typed `TFn` is refused, as every other entry refuses it.
        let memberDecl (f: IdlField) : Result<string, CodegenError> =
            (if f.Opt = HostOnly then
                 hostOnlyFn f |> Result.map ignore
             else
                 Ok())
            |> Result.bind (fun () -> tsType f.Type)
            |> Result.map (fun ty ->
                match f.Opt with
                | Optional
                | HostOnly -> SourceLit.tsKey f.Name + "?: " + ty
                | Required
                | OmitDefault _ -> SourceLit.tsKey f.Name + ": " + ty)

        // Revision 722 — a member holding an inline declaration states no key of its own: the holder's
        // type is its own members INTERSECTED with the declaration's (`& Paging`, `& GridRows`), and
        // an optional presence-keyed union admits the object carrying no case's key beside its cases.
        // Revision 732 — an inline record applied to arguments is intersected as its own MEMBERS at
        // that instantiation (`& { pageSize: number; cursor?: string }` for `Paging<string>`), never
        // as the reference `& Paging<string>`. The two are one type (the second is the alias applied,
        // the first what it is an alias of), and only the first can stand where the argument is the
        // type being declared: `type Tree = … | ({ $type: "TInl" } & Inl<Tree>)` is TS2456, a
        // circular alias, because an alias's arguments are read at once, while an object type's
        // members are read when they are asked for. An inline record holds none itself (the
        // declaration check refuses one laid inside another), so the recursion below ends at once.
        let rec inlineType (f: IdlField) (slot: InlineSlot) : Result<string, CodegenError> =
            match slot, f.Opt with
            | InlineSlot.Keyed(u, keyed), Optional ->
                Ok(
                    "("
                    + u.Name
                    + " | { "
                    + (keyed
                       |> List.map (fun k -> SourceLit.tsKey k.Key + "?: undefined")
                       |> String.concat "; ")
                    + " })"
                )
            | InlineSlot.Keyed(u, _), _ -> Ok u.Name
            | InlineSlot.Record r, _ when not (List.isEmpty r.Args) -> objectType [] (Decl.recordFieldsAt r.Decl r.Args)
            | InlineSlot.Record r, _ -> tsType (TRecord(r.Decl.Name, r.Args))

        and objectType (extra: string list) (fields: IdlField list) : Result<string, CodegenError> =
            let held =
                fields
                |> List.choose (fun f -> tsInlineOf idl f |> Option.map (inlineType f))
                |> sequenceR

            let own =
                fields
                |> List.filter (fun f -> Option.isNone (tsInlineOf idl f))
                |> List.map memberDecl
                |> sequenceR

            match own, held with
            | Error e, _
            | _, Error e -> Error e
            | Ok ms, Ok held ->
                Ok(
                    match extra @ ms, held with
                    | [], [] -> "{}"
                    | [], held -> String.concat " & " held
                    | all, held -> String.concat " & " (("{ " + String.concat "; " all + " }") :: held)
                )

        let orNever (xs: string list) =
            match xs with
            | [] -> "never"
            | _ -> String.concat " | " xs

        let enumDecls =
            enums
            |> List.map (fun e ->
                Ok(
                    tsTypeDocBlock e.Annotations
                    + "export type "
                    + e.Name
                    + " = "
                    + orNever (e.WireCases |> List.map SourceLit.tsString)
                    + ";"
                ))

        let recordDecls =
            records
            |> List.map (fun r ->
                objectType [] r.Fields
                |> Result.map (fun o ->
                    tsTypeDocBlock r.Annotations
                    + "export type "
                    + r.Name
                    + tsGeneric r.Params
                    + " = "
                    + o
                    + ";"))

        let unionDecls =
            unions
            |> List.map (fun u ->
                u.Cases
                |> List.map (fun c ->
                    // Revision 722 — a presence-keyed case is its own members: the key tells it apart.
                    // A case holding an inline record is an intersection, parenthesised among the cases.
                    // Revision 747 (D307) — and it declares every other case's key absent: a value carrying
                    // two cases' keys is no value of the type, as no document decodes to one.
                    (match u.Discrimination with
                     | UnionDiscrimination.ByPresence keyed ->
                         let others =
                             keyed
                             |> List.filter (fun k -> k.Case <> c.Tag)
                             |> List.map (fun k -> SourceLit.tsKey k.Key + "?: undefined")

                         objectType others c.Fields
                     | UnionDiscrimination.Tagged ->
                         objectType [ disc + ": " + SourceLit.tsString (u.WireTagOf c.Tag) ] c.Fields)
                    |> Result.map (fun o -> if o.Contains " & " then "(" + o + ")" else o))
                |> sequenceR
                |> Result.map (fun cases ->
                    tsTypeDocBlock u.Annotations
                    + "export type "
                    + u.Name
                    + tsGeneric u.Params
                    + " = "
                    + orNever cases
                    + ";"))

        let specDecls =
            kinds
            |> List.map (fun k ->
                objectType [ disc + ": " + SourceLit.tsString k.Tag ] k.Fields
                |> Result.map (fun o -> "export type " + k.Tag + "Spec = " + o + ";"))

        let envelope = objectType [ "id: string" ] decl.Envelope.Members
        let specs = kinds |> List.map (fun k -> k.Tag + "Spec")

        let nodeDecl =
            envelope
            |> Result.map (fun env ->
                match decl.Envelope.Kind with
                | KindPlacement.NestedUnder key ->
                    "export type NodeKind = "
                    + orNever specs
                    + ";\n"
                    + "export type Node = "
                    + env.Substring(0, env.Length - 2)
                    + "; "
                    + key
                    + ": NodeKind };"
                | KindPlacement.Merged ->
                    "export type Node = "
                    + orNever (specs |> List.map (fun s -> "(" + s + " & " + env + ")"))
                    + ";")

        // Revision 348 — the names this file declares beside the vocabulary's own: a vocabulary type
        // spelled like one of them would be declared twice, which a consumer's compiler refuses
        // far from its cause. Refused here, naming it.
        let fixedNames =
            [ "Node"; refusalTypeName ]
            @ (match decl.Envelope.Kind with
               | KindPlacement.NestedUnder _ -> [ "NodeKind" ]
               | KindPlacement.Merged -> [])
            @ specs

        let clash =
            (enums |> List.map _.Name)
            @ (unions |> List.map _.Name)
            @ (records |> List.map _.Name)
            |> List.tryFind (fun n -> List.contains n fixedNames)

        match clash with
        | Some name ->
            Error(
                CodegenError.UnsupportedConstruct(
                    sprintf "a vocabulary type named '%s' in the TypeScript declarations" name,
                    "the declaration file already declares that name for the node, a kind spec or the decode refusal",
                    "rename the type"
                )
            )
        | None ->
            [ enumDecls
              recordDecls
              unionDecls
              specDecls
              [ nodeDecl ]
              [ Ok(
                    refusalDecl
                    + "\n\n"
                    + "export declare function encodeNode(n: Node): string;\n"
                    + "export declare function decodeNode(s: string): { ok: true; value: Node } | { ok: false; error: "
                    + refusalTypeName
                    + " };"
                ) ] ]
            |> List.concat
            |> concatR "\n\n"
            |> Result.map (fun s -> normalizeEol s + "\n")

    /// Revision 505 — a TypeScript declaration file's [[Stamp]], over its normalised text.
    let tsDeclarationsStamp (idl: Idl) (body: string) : string =
        Stamp.generated (CommentStyle.Line "//") "TypeScript declarations" [ idl ] body

    /// The declarations [[typescriptDeclarationsBody]] emits, under their stamp.
    let typescriptDeclarations (decl: Decl) : Result<string, CodegenError> =
        typescriptDeclarationsBody decl |> Result.map (tsDeclarationsStamp decl.Idl)
