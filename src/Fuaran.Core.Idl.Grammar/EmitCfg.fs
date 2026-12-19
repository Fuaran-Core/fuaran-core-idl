namespace Fuaran.Core.Idl.Grammar

open Fuaran.Core

/// Lowers `LoweredGrammar` into normalized `CfgRule` productions and renders GBNF, XGrammar EBNF, and LLGuidance Lark-JSON.
module internal EmitCfg =

    type private BuildState =
        { Whitespace: WhitespaceMode
          DefRuleNames: Map<string, string>
          mutable NextHelperId: int
          ExtraRules: ResizeArray<CfgRule> }

    let private freshRule (st: BuildState) (prefix: string) (body: CfgExpr) : string =
        let idx = st.NextHelperId
        st.NextHelperId <- idx + 1
        let name = sprintf "%s_%d" prefix idx
        st.ExtraRules.Add { Name = name; Body = body }
        name

    let private wsExpr (st: BuildState) : CfgExpr =
        match st.Whitespace with
        | WhitespaceMode.Compact -> CfgExpr.EmptySeq
        | WhitespaceMode.StandardJson -> CfgExpr.Ref "ws"

    let private mkSeq (items: CfgExpr list) : CfgExpr =
        let filtered =
            items
            |> List.collect (function
                | CfgExpr.EmptySeq -> []
                | CfgExpr.Seq inner -> inner
                | other -> [ other ])

        match filtered with
        | [] -> CfgExpr.EmptySeq
        | [ one ] -> one
        | many -> CfgExpr.Seq many

    let rec private emitConstJVal (st: BuildState) (j: JVal) : CfgExpr =
        let ws = wsExpr st

        match j with
        | JStr _
        | JInt _
        | JBool _
        | JFloat _ -> CfgExpr.Literal(Canonical.write Rendering.CrossHost j)
        | JArr [] -> mkSeq [ CfgExpr.Literal "["; ws; CfgExpr.Literal "]" ]
        | JArr(first :: rest) ->
            let tail =
                rest
                |> List.collect (fun item -> [ ws; CfgExpr.Literal ","; ws; emitConstJVal st item ])

            mkSeq (
                [ CfgExpr.Literal "["; ws; emitConstJVal st first ]
                @ tail
                @ [ ws; CfgExpr.Literal "]" ]
            )
        | JObj [] -> mkSeq [ CfgExpr.Literal "{"; ws; CfgExpr.Literal "}" ]
        | JObj pairs ->
            let sorted =
                pairs
                |> List.sortWith (fun (a, _) (b, _) -> Fuaran.Core.Idl.ScalarText.compare a b)

            let prop (k: string, v: JVal) =
                mkSeq
                    [ CfgExpr.Literal(Lexical.jsonQuotedLiteral k)
                      ws
                      CfgExpr.Literal ":"
                      ws
                      emitConstJVal st v ]

            match sorted with
            | [] -> mkSeq [ CfgExpr.Literal "{"; ws; CfgExpr.Literal "}" ]
            | first :: rest ->
                let tail = rest |> List.collect (fun kv -> [ ws; CfgExpr.Literal ","; ws; prop kv ])

                mkSeq ([ CfgExpr.Literal "{"; ws; prop first ] @ tail @ [ ws; CfgExpr.Literal "}" ])

    /// Builds an $O(m)$ suffix-chain production accepting any non-empty strictly ascending subset of `elemExprs`.
    let private buildOrderedSubsetChain (st: BuildState) (prefix: string) (elemExprs: CfgExpr list) : string =
        let arr = List.toArray elemExprs
        let mutable nextRuleName = ""

        for idx = arr.Length - 1 downto 0 do
            let item = arr[idx]

            let body =
                if idx = arr.Length - 1 then
                    item
                else
                    let ws = wsExpr st

                    CfgExpr.Alt
                        [ mkSeq
                              [ item
                                CfgExpr.Opt(mkSeq [ ws; CfgExpr.Literal ","; ws; CfgExpr.Ref nextRuleName ]) ]
                          CfgExpr.Ref nextRuleName ]

            nextRuleName <- freshRule st prefix body

        nextRuleName

    let rec private emitIr (st: BuildState) (node: IrNode) : CfgExpr =
        let ws = wsExpr st

        match node with
        | IrNode.Empty -> CfgExpr.Literal "__UNINHABITED__"
        | IrNode.ConstJson j -> emitConstJVal st j
        | IrNode.StringAny -> CfgExpr.Ref "p_str"
        | IrNode.StringEnum syms ->
            let lits = syms |> List.map (fun s -> CfgExpr.Literal(Lexical.jsonQuotedLiteral s))

            match lits with
            | [ one ] -> one
            | many -> CfgExpr.Alt many
        | IrNode.StringScalar kind ->
            match kind with
            | StringScalarKind.Int64 -> CfgExpr.Ref "p_int64"
            | StringScalarKind.Decimal -> CfgExpr.Ref "p_decimal"
            | StringScalarKind.Bytes -> CfgExpr.Ref "p_bytes"
            | StringScalarKind.TimeOfDay -> CfgExpr.Ref "p_time"
            | StringScalarKind.Duration -> CfgExpr.Ref "p_duration"
            | StringScalarKind.Hosted fmt ->
                match fmt with
                | Fuaran.Core.Idl.HostedFormat.Date -> CfgExpr.Ref "p_date"
                | Fuaran.Core.Idl.HostedFormat.DateTime -> CfgExpr.Ref "p_datetime"
                | Fuaran.Core.Idl.HostedFormat.Uuid -> CfgExpr.Ref "p_uuid"
        | IrNode.Int32 -> CfgExpr.Ref "p_int32"
        | IrNode.Float -> CfgExpr.Ref "p_float"
        | IrNode.FloatNumericOnly -> CfgExpr.Ref "p_float_num"
        | IrNode.Bool -> CfgExpr.Ref "p_bool"
        | IrNode.Ref defName ->
            let rName =
                Map.tryFind defName st.DefRuleNames
                |> Option.defaultValue ("d_" + defName.ToLowerInvariant())

            CfgExpr.Ref rName
        | IrNode.Alt branches ->
            let bs = branches |> List.map (emitIr st)

            match bs with
            | [ one ] -> one
            | many -> CfgExpr.Alt many
        | IrNode.Tuple [] -> mkSeq [ CfgExpr.Literal "["; ws; CfgExpr.Literal "]" ]
        | IrNode.Tuple items ->
            match items |> List.map (emitIr st) with
            | [] -> mkSeq [ CfgExpr.Literal "["; ws; CfgExpr.Literal "]" ]
            | first :: rest ->
                let tail = rest |> List.collect (fun x -> [ ws; CfgExpr.Literal ","; ws; x ])

                mkSeq ([ CfgExpr.Literal "["; ws; first ] @ tail @ [ ws; CfgExpr.Literal "]" ])
        | IrNode.Array(IrNode.StringEnum syms, minItems, true) when syms.Length <= 24 ->
            let lits = syms |> List.map (fun s -> CfgExpr.Literal(Lexical.jsonQuotedLiteral s))

            if List.isEmpty lits then
                mkSeq [ CfgExpr.Literal "["; ws; CfgExpr.Literal "]" ]
            else
                let chain = buildOrderedSubsetChain st "set_tail" lits

                if minItems > 0 then
                    mkSeq [ CfgExpr.Literal "["; ws; CfgExpr.Ref chain; ws; CfgExpr.Literal "]" ]
                else
                    mkSeq
                        [ CfgExpr.Literal "["
                          ws
                          CfgExpr.Opt(mkSeq [ CfgExpr.Ref chain; ws ])
                          CfgExpr.Literal "]" ]
        | IrNode.Array(IrNode.ConstJson(JStr s), minItems, true) ->
            let lit = CfgExpr.Literal(Lexical.jsonQuotedLiteral s)

            if minItems > 0 then
                mkSeq [ CfgExpr.Literal "["; ws; lit; ws; CfgExpr.Literal "]" ]
            else
                mkSeq [ CfgExpr.Literal "["; ws; CfgExpr.Opt(mkSeq [ lit; ws ]); CfgExpr.Literal "]" ]
        | IrNode.Array(item, minItems, _) ->
            let elem = emitIr st item
            let tail = CfgExpr.Star(mkSeq [ ws; CfgExpr.Literal ","; ws; elem ])

            if minItems <= 0 then
                mkSeq
                    [ CfgExpr.Literal "["
                      ws
                      CfgExpr.Opt(mkSeq [ elem; tail; ws ])
                      CfgExpr.Literal "]" ]
            else
                let mutable reqElems = [ elem ]

                for _ = 2 to minItems do
                    reqElems <- reqElems @ [ ws; CfgExpr.Literal ","; ws; elem ]

                mkSeq ([ CfgExpr.Literal "["; ws ] @ reqElems @ [ tail; ws; CfgExpr.Literal "]" ])
        | IrNode.MapObject value ->
            let valExpr = emitIr st value
            let entry = mkSeq [ CfgExpr.Ref "p_str"; ws; CfgExpr.Literal ":"; ws; valExpr ]
            let tail = CfgExpr.Star(mkSeq [ ws; CfgExpr.Literal ","; ws; entry ])

            mkSeq
                [ CfgExpr.Literal "{"
                  ws
                  CfgExpr.Opt(mkSeq [ entry; tail; ws ])
                  CfgExpr.Literal "}" ]
        | IrNode.Object [] -> mkSeq [ CfgExpr.Literal "{"; ws; CfgExpr.Literal "}" ]
        | IrNode.Object props ->
            let propExpr (p: IrProp) =
                mkSeq
                    [ CfgExpr.Literal(Lexical.jsonQuotedLiteral p.Name)
                      ws
                      CfgExpr.Literal ":"
                      ws
                      emitIr st p.Value ]

            match props |> List.tryFindIndex _.Required with
            | Some firstReqIdx ->
                let parts =
                    props
                    |> List.mapi (fun i p ->
                        let pe = propExpr p

                        if i < firstReqIdx then
                            CfgExpr.Opt(mkSeq [ pe; ws; CfgExpr.Literal ","; ws ])
                        elif i = firstReqIdx then
                            pe
                        elif p.Required then
                            mkSeq [ ws; CfgExpr.Literal ","; ws; pe ]
                        else
                            CfgExpr.Opt(mkSeq [ ws; CfgExpr.Literal ","; ws; pe ]))

                mkSeq ([ CfgExpr.Literal "{"; ws ] @ parts @ [ ws; CfgExpr.Literal "}" ])
            | None ->
                // All properties optional: emit linear O(n) right-to-left ordered suffix chain
                let chain = buildOrderedSubsetChain st "obj_tail" (props |> List.map propExpr)

                mkSeq
                    [ CfgExpr.Literal "{"
                      ws
                      CfgExpr.Opt(mkSeq [ CfgExpr.Ref chain; ws ])
                      CfgExpr.Literal "}" ]

    let private sanitizeLowerRuleName (index: int) (raw: string) : string =
        let cleaned =
            raw.ToCharArray()
            |> Array.map (fun c ->
                if (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') then
                    string c
                elif c >= 'A' && c <= 'Z' then
                    string (char (int c + 32))
                else
                    "_")
            |> String.concat ""

        sprintf "d%d_%s" index cleaned

    /// Builds the pruned, topologically closed `CfgRule list` with `"root"` as rule 0.
    let buildRules (lowered: LoweredGrammar) : CfgRule list =
        let defRuleNames =
            lowered.Defs
            |> List.mapi (fun idx (name, _) -> name, sanitizeLowerRuleName idx name)
            |> Map.ofList

        let st: BuildState =
            { Whitespace = lowered.Whitespace
              DefRuleNames = defRuleNames
              NextHelperId = 0
              ExtraRules = ResizeArray() }

        let defRules =
            lowered.Defs
            |> List.map (fun (name, body) ->
                { Name = defRuleNames[name]
                  Body = emitIr st body })

        let ws = wsExpr st
        let rootBody = mkSeq [ ws; emitIr st lowered.Root; ws ]
        let rootRule = { Name = "root"; Body = rootBody }

        let floatNumericOnly =
            match Lexical.floatCfg with
            | CfgExpr.Alt(withFrac :: int53 :: _) -> CfgExpr.Alt [ withFrac; int53 ]
            | other -> other

        let primitiveCatalog: (string * CfgExpr) list =
            [ "ws", Lexical.whitespaceRule lowered.Whitespace
              "p_str", Lexical.jsonStringRule "p_char"
              "p_char", Lexical.jsonStringCharCfg
              "p_int32", Lexical.int32Cfg
              "p_float", Lexical.floatCfg
              "p_float_num", floatNumericOnly
              "p_bool", Lexical.boolCfg
              "p_int64", Lexical.int64StringCfg
              "p_decimal", Lexical.decimalStringCfg
              "p_bytes", Lexical.bytesStringCfg
              "p_time", Lexical.timeOfDayStringCfg
              "p_duration", Lexical.durationStringCfg
              "p_date", Lexical.hostedFormatCfg Fuaran.Core.Idl.HostedFormat.Date
              "p_datetime", Lexical.hostedFormatCfg Fuaran.Core.Idl.HostedFormat.DateTime
              "p_uuid", Lexical.hostedFormatCfg Fuaran.Core.Idl.HostedFormat.Uuid ]

        let allCandidates =
            [ rootRule ]
            @ defRules
            @ (st.ExtraRules |> Seq.toList)
            @ (primitiveCatalog |> List.map (fun (n, b) -> { Name = n; Body = b }))

        let candidateMap = allCandidates |> List.map (fun r -> r.Name, r.Body) |> Map.ofList
        let mutable reachable: Set<string> = Set.empty

        let rec markExpr (e: CfgExpr) =
            match e with
            | CfgExpr.Ref name ->
                if not (reachable.Contains name) then
                    reachable <- reachable.Add name

                    match Map.tryFind name candidateMap with
                    | Some body -> markExpr body
                    | None -> ()
            | CfgExpr.Seq xs
            | CfgExpr.Alt xs -> List.iter markExpr xs
            | CfgExpr.Opt inner
            | CfgExpr.Star inner
            | CfgExpr.Plus inner -> markExpr inner
            | CfgExpr.EmptySeq
            | CfgExpr.Literal _
            | CfgExpr.CharClass _ -> ()

        reachable <- reachable.Add "root"
        markExpr rootRule.Body

        allCandidates |> List.filter (fun r -> reachable.Contains r.Name)

    // -----------------------------------------------------------------------
    // Target format renderers: GBNF, XGrammar EBNF, LLGuidance Lark-JSON
    // -----------------------------------------------------------------------

    let private escapeEbnfStringChar (c: char) : string =
        match c with
        | '"' -> "\\\""
        | '\\' -> "\\\\"
        | '\n' -> "\\n"
        | '\r' -> "\\r"
        | '\t' -> "\\t"
        | _ when int c < 0x20 || int c = 0x7F -> sprintf "\\x%02X" (int c)
        | _ -> string c

    let private escapeEbnfLiteral (s: string) : string =
        "\""
        + (s.ToCharArray() |> Array.map escapeEbnfStringChar |> String.concat "")
        + "\""

    let private escapeCodeInClass (code: int) : string =
        match char code with
        | ']' -> "\\]"
        | '\\' -> "\\\\"
        | '-' -> "\\-"
        | '^' -> "\\^"
        | '\n' -> "\\n"
        | '\r' -> "\\r"
        | '\t' -> "\\t"
        | _ when code < 0x20 || code = 0x7F -> sprintf "\\x%02X" code
        | _ when code > 0x7F -> sprintf "\\u%04X" code
        | c -> string c

    /// Detects the UTF-16 BMP + surrogate-pair JSON unescaped character pattern in `p_char` and emits
    /// the UTF-8 Unicode-scalar character class `[^"\\\x00-\x1F]` expected by GBNF, XGrammar, and Lark.
    let private isUtf16UnescapedBmpRange (ranges: CharRange list) : bool =
        ranges |> List.exists (fun r -> r.Hi = 0xD7FF)

    let private isUtf16SurrogatePairSeq (expr: CfgExpr) : bool =
        match expr with
        | CfgExpr.Seq [ CfgExpr.CharClass(false, [ r1 ]); CfgExpr.CharClass(false, [ r2 ]) ] ->
            r1.Lo = 0xD800 && r2.Lo = 0xDC00
        | _ -> false

    let private renderCharClassEbnf (negated: bool) (ranges: CharRange list) : string =
        if not negated && isUtf16UnescapedBmpRange ranges then
            "[^\"\\\\\\x00-\\x1F]"
        else
            let prefix = if negated then "[^" else "["

            let body =
                ranges
                |> List.map (fun r ->
                    if r.Lo = r.Hi then
                        escapeCodeInClass r.Lo
                    else
                        escapeCodeInClass r.Lo + "-" + escapeCodeInClass r.Hi)
                |> String.concat ""

            prefix + body + "]"

    let private gbnfRuleName (hyphenate: bool) (name: string) : string =
        if hyphenate && name <> "root" then
            name.Replace('_', '-')
        else
            name

    let rec private renderEbnfExpr (hyphenate: bool) (prec: int) (expr: CfgExpr) : string =
        let wrap needed s =
            if prec > needed then "(" + s + ")" else s

        match expr with
        | CfgExpr.EmptySeq -> "\"\""
        | CfgExpr.Literal s -> escapeEbnfLiteral s
        | CfgExpr.CharClass(neg, ranges) -> renderCharClassEbnf neg ranges
        | CfgExpr.Ref name -> gbnfRuleName hyphenate name
        | CfgExpr.Opt inner -> renderEbnfExpr hyphenate 3 inner + "?"
        | CfgExpr.Star inner -> renderEbnfExpr hyphenate 3 inner + "*"
        | CfgExpr.Plus inner -> renderEbnfExpr hyphenate 3 inner + "+"
        | CfgExpr.Seq items ->
            let nonSurrogate = items |> List.filter (not << isUtf16SurrogatePairSeq)

            match nonSurrogate with
            | [] -> "\"\""
            | [ one ] -> renderEbnfExpr hyphenate prec one
            | many -> many |> List.map (renderEbnfExpr hyphenate 2) |> String.concat " " |> wrap 2
        | CfgExpr.Alt branches ->
            let cleaned = branches |> List.filter (not << isUtf16SurrogatePairSeq)

            match cleaned with
            | [] -> "\"\""
            | [ one ] -> renderEbnfExpr hyphenate prec one
            | many -> many |> List.map (renderEbnfExpr hyphenate 1) |> String.concat " | " |> wrap 1

    /// Renders `rules` in `llama.cpp` GBNF format.
    let renderGbnf (rules: CfgRule list) : string =
        rules
        |> List.map (fun r -> sprintf "%s ::= %s" (gbnfRuleName true r.Name) (renderEbnfExpr true 0 r.Body))
        |> String.concat "\n"

    /// Renders `rules` in `vLLM`/`SGLang` XGrammar EBNF format (`[a-z_][a-z0-9_]*` identifiers).
    let renderXGrammar (rules: CfgRule list) : string =
        rules
        |> List.map (fun r -> sprintf "%s ::= %s" r.Name (renderEbnfExpr false 0 r.Body))
        |> String.concat "\n"

    let private escapeLarkRegexCode (code: int) : string =
        match char code with
        | '/' -> "\\/"
        | ']' -> "\\]"
        | '\\' -> "\\\\"
        | '-' -> "\\-"
        | '^' -> "\\^"
        | '\n' -> "\\n"
        | '\r' -> "\\r"
        | '\t' -> "\\t"
        | _ when code < 0x20 || code = 0x7F -> sprintf "\\x%02x" code
        | _ when code > 0x7F -> sprintf "\\u%04x" code
        | c -> string c

    let private renderLarkCharClass (negated: bool) (ranges: CharRange list) : string =
        if not negated && isUtf16UnescapedBmpRange ranges then
            "/[^\"\\\\\\x00-\\x1f]/"
        else
            let prefix = if negated then "/[^" else "/["

            let body =
                ranges
                |> List.map (fun r ->
                    if r.Lo = r.Hi then
                        escapeLarkRegexCode r.Lo
                    else
                        escapeLarkRegexCode r.Lo + "-" + escapeLarkRegexCode r.Hi)
                |> String.concat ""

            prefix + body + "]/"

    let rec private renderLarkExpr (prec: int) (expr: CfgExpr) : string =
        let wrap needed s =
            if prec > needed then "(" + s + ")" else s

        match expr with
        | CfgExpr.EmptySeq -> "\"\""
        | CfgExpr.Literal s -> escapeEbnfLiteral s
        | CfgExpr.CharClass(neg, ranges) -> renderLarkCharClass neg ranges
        | CfgExpr.Ref name -> name
        | CfgExpr.Opt inner -> renderLarkExpr 3 inner + "?"
        | CfgExpr.Star inner -> renderLarkExpr 3 inner + "*"
        | CfgExpr.Plus inner -> renderLarkExpr 3 inner + "+"
        | CfgExpr.Seq items ->
            let nonSurrogate = items |> List.filter (not << isUtf16SurrogatePairSeq)

            match nonSurrogate with
            | [] -> "\"\""
            | [ one ] -> renderLarkExpr prec one
            | many -> many |> List.map (renderLarkExpr 2) |> String.concat " " |> wrap 2
        | CfgExpr.Alt branches ->
            let cleaned = branches |> List.filter (not << isUtf16SurrogatePairSeq)

            match cleaned with
            | [] -> "\"\""
            | [ one ] -> renderLarkExpr prec one
            | many -> many |> List.map (renderLarkExpr 1) |> String.concat " | " |> wrap 1

    /// Renders `rules` in LLGuidance `TopLevelGrammar` JSON format wrapping a Lark grammar (`start: root`).
    let renderLlGuidance (rules: CfgRule list) : string =
        let larkLines =
            "start: root"
            :: (rules |> List.map (fun r -> sprintf "%s: %s" r.Name (renderLarkExpr 0 r.Body)))

        let larkText = String.concat "\n" larkLines

        let topLevel =
            JObj [ "grammars", JArr [ JObj [ "lark_grammar", JStr larkText; "name", JStr "root" ] ] ]

        Canonical.write Rendering.CrossHost topLevel
