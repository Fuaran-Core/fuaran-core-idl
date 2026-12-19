namespace Fuaran.Core.Idl.Emit

open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Emit.Core
open Fuaran.Core.Idl.Emit.FSharpDefaults

/// The F# scaffold leg — an authored node tree as compilable host source, every wire string
/// through an escaped literal — and the provenance header both scaffold legs carry.
module internal Scaffold =

    // -----------------------------------------------------------------------
    // ref-317 syntax-tree-emission leg + ref-321 trust boundary. The
    // wire→source SCAFFOLD mode: emit host SOURCE that constructs a specific
    // node tree (the AI-emitted wire becomes compilable host code). This is the
    // only path where wire-derived VALUES land in source, so it is the
    // template-injection surface — every wire string goes through an escaped
    // literal (`SourceLit.fsString`), and an unsupported feature ERRORS rather than
    // mis-emitting. A hostile string therefore cannot break out of a literal:
    // proven by the breakout tests (a value crafted to inject code emerges only
    // as escaped data). The encoder MODULES above carry no wire DATA, but they do
    // carry IDL-authored TEXT — the discriminator, enum wire strings, a category,
    // annotation prose — and an `idl.json` is untrusted input (DECISIONS D95). So
    // the modules' claim is the same as this leg's, made the same way: every
    // splice of that text goes through `SourceLit` (Revision 292), and every name
    // spliced as an IDENTIFIER is one `Declare.errors` admits.
    // -----------------------------------------------------------------------

    /// Revision 252 — the value emitter's refusals, typed. Every arm of [[fsharpValue]]
    /// that cannot render answers with one of these rather than with a sentence, so the
    /// scaffold leg refuses in Revision 195's shape like every module emitter already did.
    let valueRefusal (construct: string) (alternative: string) : CodegenError =
        CodegenError.UnsupportedConstruct(
            construct,
            "GP5: the scaffold leg names what it cannot construct rather than emitting source that does not compile",
            alternative
        )

    /// A value that does not fit its declared type, or a name the vocabulary does not
    /// declare — the authored value is wrong, not the generator.
    let valueMismatch (what: string) : CodegenError =
        valueRefusal what "author the value against the vocabulary's declaration (Encode.encode refuses the same value)"

    /// Revision 252 — an escaped F# expression constructing a `JVal`, for the hosted arm of
    /// [[fsharpValue]]. Every string (keys included) goes through `SourceLit.fsString`, so wire data
    /// stays data; a negative integer is parenthesised (`JInt(-5)`, not `JInt -5`). `None` for
    /// a non-finite float, which has no F# literal.
    let rec fsJValLit (j: JVal) : string option =
        match j with
        | JStr s -> Some("JStr " + SourceLit.fsString s)
        | JInt i -> Some(sprintf "JInt(%d)" i)
        | JBool b -> Some(if b then "JBool true" else "JBool false")
        | JFloat f when System.Double.IsFinite f -> Some("JFloat(" + fsFloatLit f + ")")
        | JFloat _ -> None
        | JArr xs ->
            let items = xs |> List.map fsJValLit

            if items |> List.forall Option.isSome then
                Some("JArr [ " + (items |> List.choose id |> String.concat "; ") + " ]")
            else
                None
        | JObj fs ->
            let members =
                fs
                |> List.map (fun (k, v) ->
                    fsJValLit v |> Option.map (fun e -> "(" + SourceLit.fsString k + ", " + e + ")"))

            if members |> List.forall Option.isSome then
                Some("JObj [ " + (members |> List.choose id |> String.concat "; ") + " ]")
            else
                None

    /// Revision 524 — the F# printer of an authored value ([[ValueTraversal]]): a construction
    /// expression over the generated types, each hosted slot's place a binder (`__h<i>`) and its
    /// `(decode, literal)` pair appended to `hosted` in emission order.
    let private valuePrinter (hosted: ResizeArray<string * string>) (idl: Idl) : ValuePrinter =
        let msg = Decl.msgCarrying idl

        { Mismatch = valueMismatch
          // Revision 292 — a scalar is the DECLARED-DEFAULT literal ([[fsDefaultLit]]): one spelling
          // for a value in source, so the scaffold no longer writes a whole float as `2` (an int
          // literal, FS0001 at a float slot), and its string literal is the [[SourceLit.fsString]]
          // every other F# literal is.
          Leaf =
            fun walk t v ->
                let walkValue = walk.Value

                match t, v with
                | TStr, VStr _
                | TInt, VInt _
                | TBool, VBool _ -> Some(fsDefaultLit idl t v)
                | TFloat, (VFloat _ | VInt _) ->
                    Some(
                        fsDefaultLit idl t v
                        |> Result.mapError (fun _ -> valueMismatch "a non-finite float, which has no F# literal")
                    )
                // Revision 639 (D251) — the wider data universe, in the F# host's shapes.
                | TInt64, VStr s when ScalarText.isInt64 s -> Some(Ok(s + "L"))
                | TBytes, VStr s when ScalarText.isBytes s ->
                    Some(
                        Ok(
                            "[| "
                            + (System.Convert.FromBase64String s
                               |> Array.map (fun b -> string b + "uy")
                               |> String.concat "; ")
                            + " |]"
                        )
                    )
                | TDecimal, VStr s when ScalarText.isDecimal s -> Some(Ok(SourceLit.fsString s))
                | TTimeOfDay, VStr s when ScalarText.isTimeOfDay s -> Some(Ok(SourceLit.fsString s))
                | TDuration, VStr s when ScalarText.isDuration s -> Some(Ok(SourceLit.fsString s))
                | TTuple cs, VList xs when List.length cs = List.length xs ->
                    List.map2 walkValue cs xs
                    |> sequenceR
                    |> Result.map (fun items -> "(" + String.concat ", " items + ")")
                    |> Some
                | TSet e, VList xs ->
                    xs
                    |> List.map (walkValue e)
                    |> sequenceR
                    |> Result.map (fun items -> "(Set.ofList [ " + String.concat "; " items + " ])")
                    |> Some
                | TKeyedMap(k, vt), VList pairs ->
                    pairs
                    |> List.map (function
                        | VList [ kv; vv ] -> walkValue (TTuple [ k; vt ]) (VList [ kv; vv ])
                        | _ -> Error(valueMismatch "a keyed map entry that is not a [key, value] pair"))
                    |> sequenceR
                    |> Result.map (fun items -> "(Map.ofList [ " + String.concat "; " items + " ])")
                    |> Some
                // Revision 252 — a hosted slot that DECLARES its wire form is scaffolded through its
                // own codec: the wire value (checked against the form first) is emitted as an
                // escaped `JVal` literal and handed to the slot's `Decode` expression, so the host
                // value is built by the one function that defines it. A value outside the form is
                // refused here rather than at the scaffold's run time.
                | THosted({ Wire = Some w } as h), VJson j ->
                    let inForm =
                        match Decode.value idl w j, h.Format, j with
                        | Error m, _, _ -> Error m
                        | Ok _, None, _ -> Ok()
                        | Ok _, Some fmt, JStr s when HostedFormat.admits fmt s -> Ok()
                        | Ok _, Some fmt, _ -> Error(sprintf "not a '%s' string" (HostedFormat.name fmt))

                    match inForm, fsJValLit j with
                    | Error m, _ ->
                        Some(Error(valueMismatch (sprintf "a hosted value outside its declared wire form (%s)" m)))
                    | _, None ->
                        Some(Error(valueMismatch "a hosted value holding a non-finite float, which has no F# literal"))
                    | Ok(), Some lit ->
                        // Revision 384 — the decode is HOISTED: the slot's place in the value is a
                        // binder, and `fsharpValue` binds it through the slot's codec ahead of the
                        // value, so a codec that refuses answers a `DecodeError` rather than raising
                        // (it used to emit `failwith`).
                        hosted.Add((h.Decode, lit))
                        Some(Ok(sprintf "__h%d" (hosted.Count - 1)))
                | _ -> None
          // Revision 252 — an enum literal resolves through [[IdlEnum.CaseOf]] to the HOST case the
          // generated type declares (the wire string is not an F# identifier in general).
          Enum = fsDefaultLit idl
          List = fun items -> "[ " + String.concat "; " items + " ]"
          // Revision 524 (511.t4) — the SCAFFOLD site of the one presence rule: a host-only field has
          // no wire projection, so a wire value at its name is not its value; it takes the
          // placeholder. A union case's positional members honour presence too: an `Optional`
          // one is `Some(…)` / `None`, as its generated declaration says.
          Member =
            fun f mv walk ->
                match
                    fsMember walk (fsDefaultLit idl f.Type) (fun v -> CodegenError.UnsupportedDefault(f.Type, v)) f mv
                with
                | Some r -> r |> Result.map Some
                | None -> Ok None
          Record =
            fun r members ->
                members
                |> List.map (fun (f, e) -> pascal f.Name + " = " + e)
                |> recordLit r.Name
          // Revision 749 — a case is spelled as every F# value printer spells it ([[fsCaseExpr]]).
          Union =
            fun u c members ->
                match members with
                | [] -> fsCaseExpr msg u c.Tag
                | ps -> sprintf "%s(%s)" (fsCaseExpr msg u c.Tag) (ps |> List.map snd |> String.concat ", ")
          // ref-698 — the envelope's assignments sit on the `Node` record itself (`Style =
          // Some …`), the kind's on the spec record.
          Node =
            fun id k kindMembers envMembers ->
                sprintf
                    "{ Id = %s; Kind = NodeKind.%s %s%s }"
                    (SourceLit.fsString id)
                    k.Tag
                    (kindMembers
                     |> List.map (fun (f, e) -> pascal f.Name + " = " + e)
                     |> recordLit (k.Tag + "Spec"))
                    (envMembers
                     |> List.map (fun (f, e) -> "; " + pascal f.Name + " = " + e)
                     |> String.concat "")
          // What remains is REFUSED by construct, never mis-emitted: a hosted slot's value is a
          // host type only its own codec knows how to build (unless its wire form is declared,
          // above), a closure is behaviour (human-bound, ref-318), and a JSON / map / sentinel /
          // op slot has no scaffold arm yet.
          Unmatched =
            fun t _ ->
                match t with
                | THosted h ->
                    valueRefusal
                        (sprintf "a value of the hosted slot '%s'" h.FSharp)
                        "construct the host value in hand-written source and assign it to the field; the scaffold carries wire data, and a hosted slot's value is the host codec's"
                | TFn _
                | TClosure ->
                    valueRefusal
                        "a closure-typed value"
                        "behaviour is human-bound (Revision 318): assign the closure in hand-written source"
                | TJson
                | TMap _
                | TOpaque
                | TKind
                | TOp
                | TVar _ ->
                    valueRefusal
                        (sprintf "a value at %A, which the scaffold leg has no arm for" t)
                        "author the slot in hand-written source, or scaffold the surrounding node without it"
                | _ -> valueMismatch (sprintf "a value that does not match IDL type %A" t) }

    /// Emit an F# value-construction expression for an authored `IdlValue` of
    /// type `t`, building values of the GENERATED types (`Gen.fsharpModule`'s). Wire-derived
    /// strings route through `SourceLit.fsString`; an unsupported shape is REFUSED rather than
    /// mis-emitted (the syntax-tree-emission contract), and the refusal is a [[CodegenError]]
    /// (Revision 252) — the same typed shape every module emitter returns.
    ///
    /// BREAKING (Revision 252): the error channel was a plain `string`. A caller that wants the
    /// sentence adapts with `|> Result.mapError CodegenError.describe`.
    ///
    /// Revision 252 also widened what it constructs: an enum literal resolves through
    /// [[IdlEnum.CaseOf]] to the HOST case the generated type declares (the wire string is
    /// not an F# identifier in general — `"documents"` against `Documents`), and a
    /// [[TRecord]] value emits a record expression under the same presence rules a kind's
    /// spec record uses. A union case's positional fields honour presence too: an
    /// `Optional` one is `Some(…)` / `None`, as its generated declaration says.
    ///
    /// **Total in the code it emits, too (Revision 384).** The expression is a
    /// `Result<'T, DecodeError>` — `Ok` of the constructed value — because a hosted slot's value
    /// is built at the scaffold's run time by the slot's own codec, which can refuse it. Each
    /// hosted value is decoded ahead of the construction and bound by name; a refusal is the
    /// generated decoders' own (D109): `OutOfRange`, "a value the slot's host codec admits",
    /// with the codec's sentence. The emitted source holds no `failwith`. Where nothing hosted
    /// is reached the expression is `Ok` of the construction, so its type does not depend on the
    /// value. `DecodeError` and `DecodeCode` are written fully qualified, so the expression
    /// needs no `open`.
    let fsharpValue (idl: Idl) (t: IdlType) (v: IdlValue) : Result<string, CodegenError> =
        let hosted = ResizeArray<string * string>()

        ValueTraversal.value (valuePrinter hosted idl) idl t v
        |> Result.map (fun body ->
            let bound =
                (("Ok(" + body + ")"), List.indexed (List.ofSeq hosted) |> List.rev)
                ||> List.fold (fun inner (i, (decode, lit)) ->
                    sprintf
                        "Result.bind (fun __h%d -> %s) ((%s) (%s) |> Result.mapError (fun (__e: string) -> Fuaran.Core.DecodeError.make Fuaran.Core.DecodeCode.OutOfRange \"a value the slot's host codec admits\" __e))"
                        i
                        inner
                        decode
                        lit)

            "(" + bound + " : Result<_, Fuaran.Core.DecodeError>)")

    /// A provenance-stamp header for AI-scaffolded source (ref-321) — records
    /// the source wire hash + the typed actor so generated code is auditable +
    /// reproducible, and states the trust-split invariant: generated code is
    /// inert structure; behaviour is human-bound (named holes, ref-318).
    ///
    /// Revision 505 — written by the one [[Stamp]] renderer every generated header uses; its keyed
    /// input is the source wire's hash, which is already a content hash of what it was given.
    let provenanceHeader (commentPrefix: string) (sourceWireHash: string) (actor: string) : string =
        Stamp.render
            (CommentStyle.Line commentPrefix)
            { Act = "AI-scaffolded"
              Target = "scaffold"
              Disposition = "INERT structure; behaviour is human-bound (named holes, Revision 318)."
              Keys = [ "source-wire-hash", sourceWireHash; "actor", actor ] }
