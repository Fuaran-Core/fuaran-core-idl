namespace Fuaran.Core.Idl.Emit

open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types
open Fuaran.Core.Idl.Emit.Core
open Fuaran.Core.Idl.Emit.Annotations
open Fuaran.Core.Idl.Emit.FSharpTypes
open Fuaran.Core.Idl.Emit.FSharpDefaults
open Fuaran.Core.Idl.Emit.FSharpCanonicalForm
open Fuaran.Core.Idl.Emit.FSharpEncode
open Fuaran.Core.Idl.Emit.FSharpDecode

/// The F# printers of the INLINE declarations (an inline record, a presence-keyed union) and the
/// helpers a module takes only when its vocabulary reaches them.
module internal FSharpInline =

    // -----------------------------------------------------------------------
    // Revision 474 (DECISIONS.md D220) — the INLINE declarations. An inline record and a presence-keyed
    // union have no object of their own: each is written as a list of member pieces the holding
    // object splices in (`yield! encMembers<Name> …`), and read from the holding object's members
    // (`decMembers<Name> __fs`, `colMembers<Name> __ov __fs`). A presence-keyed union's reading picks
    // its case with `dPick` and checks each synthesised member with `dSynth`, the interpreter's
    // reading (`Idl.Decode`) defect for defect. Revision 745 — `dSynth` reads the member at its declared
    // type and compares the VALUE (its canonical re-encoding) with the declared one.
    // -----------------------------------------------------------------------

    // -----------------------------------------------------------------------
    // Revision 639 (DECISIONS.md D251) — the wider data universe's helpers, emitted only when the
    // vocabulary reaches one of its types, so every other module's bytes are unchanged. The
    // canonical-spelling predicates and the code-point comparison are the interpreter's
    // (`ScalarText`) written for a module that references only Fuaran.Core; the conformance vectors
    // under `conformance/idl/` hold the two to one reading.
    // -----------------------------------------------------------------------

    /// The encode-side helpers of the wider data universe.
    let widerEncodeHelpers: string = Template.text "fs-wider-encode.fs.txt"

    /// The decode-side helpers of the wider data universe (after [[decodeHelpers]], whose `dFail`,
    /// `dUnder` and `dList` they read; `canonicalCompare` is [[widerEncodeHelpers]]'s).
    let widerDecodeHelpers: string = Template.text "fs-wider-decode.fs.txt"

    /// The decode helpers a presence-keyed union's reading needs, emitted only when one is reached:
    /// `dPick` picks the case (the candidates whose key is present, less those whose key another
    /// candidate synthesises; two left is `OutOfRange` at the second key), `dSynth` checks a
    /// synthesised member is present, decodes at its declared type and equals its declared value.
    let keyedHelpers: string =
        [ "// Revision 474 — a presence-keyed union's case: the cases whose key is present, less those whose key"
          "// another present case synthesises. None left is `None`; two left is the both-present refusal,"
          "// `OutOfRange` at the second one's key. `rules` is each case's key and the members it synthesises."
          "let private dPick (fs: (string * JVal) list) (rules: (string * string list) list) : Result<int option, DecodeError> ="
          "    let has (k: string) = fs |> List.exists (fun (n, _) -> n = k)"
          "    let present = rules |> List.indexed |> List.filter (fun (_, (k, _)) -> has k)"
          "    let explained (i: int, (k: string, _: string list)) ="
          "        present |> List.exists (fun (j, (_, syn)) -> j <> i && List.contains k syn)"
          "    match present |> List.filter (explained >> not) with"
          "    | [] -> Ok None"
          "    | [ (i, _) ] -> Ok(Some i)"
          "    | (_, (a, _)) :: (_, (b, _)) :: _ ->"
          "        dFail DecodeCode.OutOfRange (\"at most one of \" + (rules |> List.map (fun (k, _) -> \"'\" + k + \"'\") |> String.concat \", \")) (\"'\" + b + \"' beside '\" + a + \"'\")"
          "        |> dUnder (PathSegment.Key b)"
          ""
          "// Revision 474 — a member a presence-keyed case synthesises: present, and its declared value. Revision 745 —"
          "// the member is decoded at its declared type (its refusal is under the member) and compared in value"
          "// space: its canonical re-encoding with the declared value's canonical text."
          "let private dSynth (name: string) (expected: string) (dec: JVal -> Result<'T, DecodeError>) (enc: 'T -> JVal) (fs: (string * JVal) list) : Result<unit, DecodeError> ="
          "    match fs |> List.tryFind (fun (k, _) -> k = name) with"
          "    | None -> Error(Decoder.missing name)"
          "    | Some(_, j) ->"
          "        match dec j |> dUnder (PathSegment.Key name) with"
          "        | Error e -> Error e"
          "        | Ok v when Canonical.write Rendering.CrossHost (enc v) = expected -> Ok()"
          "        | Ok _ -> dFail DecodeCode.OutOfRange expected (Canonical.write Rendering.CrossHost j) |> dUnder (PathSegment.Key name)" ]
        |> String.concat "\n"

    /// The `dPick` rules literal of a presence-keyed union.
    let pickRules (keyed: KeyedCase list) : string =
        "[ "
        + (keyed
           |> List.map (fun k ->
               match k.Synthesised with
               | [] -> sprintf "(%s, [])" (SourceLit.fsString k.Key)
               | synthesised ->
                   sprintf
                       "(%s, [ %s ])"
                       (SourceLit.fsString k.Key)
                       (synthesised |> List.map (fst >> SourceLit.fsString) |> String.concat "; "))
           |> String.concat "; ")
        + " ]"

    /// A keyed case's constructor over its members' binders: [[FSharpDecode.caseCtorOf]], at the
    /// union's decoder type arguments (a presence-keyed union declares no parameter; `'Msg` is `obj`).
    let private keyedCtor (msg: Set<string>) (u: IdlUnion) (c: IdlUnionCase) : string =
        caseCtorOf (objParams msg u.Name []) u c

    /// The synthesised members of a keyed case as `(binder, read)` pairs: each checked by `dSynth`, at
    /// its declared type's decoder and encoder.
    let private synthBinders (idl: Idl) (u: IdlUnion) (k: KeyedCase) : Result<(string * string) list, CodegenError> =
        Decl.synthesisedJson idl u k
        |> Result.bind (
            List.map (fun (name, t, j) ->
                match SlotTraversal.slotFn decPrinter t, SlotTraversal.slotFn encPrinter.Slot t with
                | Ok dec, Ok enc ->
                    Ok(
                        "()",
                        sprintf
                            "dSynth %s %s %s %s __fs"
                            (SourceLit.fsString name)
                            (SourceLit.fsString (Canonical.write Rendering.CrossHost j))
                            dec
                            enc
                    )
                | Error e, _
                | _, Error e -> Error e)
            >> sequenceR
        )

    /// An inline record's member writer: its members' pieces, read off `s`.
    /// Revision 732 — a generic one takes one encoder per type parameter, as [[recordEncoder]] does.
    let inlineRecordEncoder (msg: Set<string>) (idl: Idl) (r: IdlRecord) : Result<string, CodegenError> =
        let ps = declParams msg r.Name r.Params

        objectPieces idl r.Fields
        |> Result.map (fun pieces ->
            sprintf
                "and private encMembers%s%s%s (s: %s%s) : (string * JVal) option list =\n    [ %s ]"
                r.Name
                ps
                (encCodecParams r.Params)
                r.Name
                ps
                pieces)

    /// A presence-keyed union's member writer: per case, its members and its synthesised members,
    /// in the union's roster order.
    let keyedEncoder
        (msg: Set<string>)
        (idl: Idl)
        (u: IdlUnion)
        (keyed: KeyedCase list)
        : Result<string, CodegenError> =
        let ps = declParams msg u.Name []
        let member' = memberEncPrinter idl
        let roster = Decl.keyedRoster u

        u.Cases
        |> List.map (fun c ->
            let k =
                keyed
                |> List.tryFind (fun k -> k.Case = c.Tag)
                |> Option.defaultValue
                    { Case = c.Tag
                      Key = ""
                      Synthesised = [] }

            let own =
                c.Fields
                |> List.map (fun f ->
                    MemberEncTraversal.encMember member' c.Fields (fun g -> ident g.Name) f
                    |> Result.map (fun piece -> f.Name, MemberEncTraversal.print member' piece))
                |> sequenceR

            match own, Decl.synthesisedJson idl u k with
            | Error e, _
            | _, Error e -> Error e
            | Ok own, Ok synth ->
                let all =
                    own
                    @ (synth
                       |> List.map (fun (n, _, j) ->
                           n, sprintf "Some(%s, %s)" (SourceLit.fsString n) (FSharpDefaults.fsJValLit j)))

                let pieces =
                    roster
                    |> List.choose (fun n -> all |> List.tryFind (fun (m, _) -> m = n) |> Option.map snd)
                    |> String.concat "; "

                let pat =
                    match c.Fields with
                    | [] -> ""
                    | [ f ] -> " " + ident f.Name
                    | fs -> " (" + (fs |> List.map (fun f -> ident f.Name) |> String.concat ", ") + ")"

                Ok(sprintf "    | %s.%s%s -> [ %s ]" u.Name c.Tag pat pieces))
        |> sequenceR
        |> Result.map (fun arms ->
            sprintf
                "and private encMembers%s%s (v: %s%s) : (string * JVal) option list =\n    match v with\n%s"
                u.Name
                ps
                u.Name
                ps
                (String.concat "\n" arms))

    /// An inline record's member reader: its members read from the holding object `__fs`.
    let inlineRecordDecoder (msg: Set<string>) (idl: Idl) (r: IdlRecord) : Result<string, CodegenError> =
        let assigns =
            r.Fields |> List.map (fun f -> sprintf "%s = %s" (pascal f.Name) (ident f.Name))

        fieldBinders idl r.Fields
        |> Result.map (fun binders ->
            sprintf
                "and private decMembers%s%s%s (__fs: (string * JVal) list) : Result<%s%s, DecodeError> =\n%s"
                r.Name
                (explicitParams r.Params)
                (decCodecParams r.Params)
                r.Name
                (objParams msg r.Name r.Params)
                (bindChain "    " binders ("Ok " + recordLit r.Name assigns) 0))

    /// A presence-keyed union's reader: the case `dPick` names, its members, then its synthesised
    /// members; `None` when no case's key is present.
    let keyedDecoder
        (msg: Set<string>)
        (idl: Idl)
        (u: IdlUnion)
        (keyed: KeyedCase list)
        : Result<string, CodegenError> =
        u.Cases
        |> List.mapi (fun i c ->
            match keyed |> List.tryFind (fun k -> k.Case = c.Tag) with
            | None -> Ok ""
            | Some k ->
                match fieldBinders idl c.Fields, synthBinders idl u k with
                | Error e, _
                | _, Error e -> Error e
                | Ok binders, Ok synth ->
                    Ok(
                        sprintf
                            "    | Some %d ->\n%s"
                            i
                            (bindChain "        " (binders @ synth) (sprintf "Ok(Some(%s))" (keyedCtor msg u c)) 0)
                    ))
        |> sequenceR
        |> Result.map (fun arms ->
            sprintf
                "and private decMembers%s (__fs: (string * JVal) list) : Result<%s%s option, DecodeError> =\n    dPick __fs %s |> Result.bind (fun __i ->\n    match __i with\n%s\n    | _ -> Ok None)"
                u.Name
                u.Name
                (objParams msg u.Name [])
                (pickRules keyed)
                (arms |> List.filter (fun a -> a <> "") |> String.concat "\n"))

    /// An inline record's collecting member reader.
    let inlineRecordColDecoder (msg: Set<string>) (r: IdlRecord) (members: (IdlField * string) list) : string =
        let assigns =
            r.Fields |> List.map (fun f -> sprintf "%s = %s" (pascal f.Name) (ident f.Name))

        let binders = members |> List.map (fun (f, e) -> ident f.Name, e)

        sprintf
            "and private colMembers%s%s (__ov: CollectingDecoders)%s (j: JVal) (__fs: (string * JVal) list) : Result<%s%s, DecodeError list> =\n%s%s%s"
            r.Name
            (explicitParams r.Params)
            (colCodecParams r.Params)
            r.Name
            (objParams msg r.Name r.Params)
            (decBindings r.Params)
            (holderBinding "    " r.Name members)
            (collectAll "    " binders ("Ok " + recordLit r.Name assigns))

    /// A presence-keyed union's collecting reader: [[keyedDecoder]]'s walk, every defect collected.
    let keyedColDecoder
        (msg: Set<string>)
        (idl: Idl)
        (read: IdlField list -> Result<(IdlField * string) list, CodegenError>)
        (u: IdlUnion)
        (keyed: KeyedCase list)
        : Result<string, CodegenError> =
        u.Cases
        |> List.mapi (fun i c ->
            match keyed |> List.tryFind (fun k -> k.Case = c.Tag) with
            | None -> Ok ""
            | Some k ->
                match read c.Fields, synthBinders idl u k with
                | Error e, _
                | _, Error e -> Error e
                | Ok members, Ok synth ->
                    let binders =
                        (members |> List.map (fun (f, e) -> ident f.Name, e))
                        @ (synth |> List.map (fun (v, e) -> v, sprintf "cOne (%s)" e))

                    Ok(
                        sprintf
                            "    | Some %d ->\n%s%s"
                            i
                            (holderBinding "        " (u.Name + "." + c.Tag) members)
                            (collectAll "        " binders (sprintf "Ok(Some(%s))" (keyedCtor msg u c)))
                    ))
        |> sequenceR
        |> Result.map (fun arms ->
            sprintf
                "and private colMembers%s (__ov: CollectingDecoders) (j: JVal) (__fs: (string * JVal) list) : Result<%s%s option, DecodeError list> =\n    dPick __fs %s |> cOne |> Result.bind (fun __i ->\n    match __i with\n%s\n    | _ -> Ok None)"
                u.Name
                u.Name
                (objParams msg u.Name [])
                (pickRules keyed)
                (arms |> List.filter (fun a -> a <> "") |> String.concat "\n"))
