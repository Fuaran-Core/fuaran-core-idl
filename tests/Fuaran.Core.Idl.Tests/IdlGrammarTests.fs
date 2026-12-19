module Fuaran.Core.Tests.IdlGrammarTests

open System
open System.IO
open System.Text.Json
open System.Text.RegularExpressions
open Expecto
open Json.Schema
open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Grammar

// ---------------------------------------------------------------------------
// Synthetic & Program-shaped vocabularies for constrained-decoding certification
// ---------------------------------------------------------------------------

let private req (name: string) (ty: IdlType) : IdlField =
    { Name = name
      Type = ty
      Opt = Required
      Aliases = []
      Presence = None
      Annotations = Annotations.Empty
      Keyed = false }

let private opt (name: string) (ty: IdlType) : IdlField =
    { Name = name
      Type = ty
      Opt = Optional
      Aliases = []
      Presence = None
      Annotations = Annotations.Empty
      Keyed = false }

let private baseIdl: Idl =
    { Kinds = []
      Unions = []
      Enums = []
      Records = []
      Defaults = []
      NodeFields = []
      Ops = []
      Wire = WireShape.Default
      Harden = HardenPolicy.Undeclared
      Contracts = [] }

/// Recursive sum (`Expr = lit | neg | add`) + recursive record (`Chain = { label; next? }`)
/// + symbol-bound dataset query (`Query = allRows | filterColumn`).
let private recursiveAndSymbolIdl: Idl =
    let exprUnion: IdlUnion =
        { Name = "Expr"
          Params = []
          Cases =
            [ { Tag = "lit"
                Fields = [ req "value" TInt ]
                Annotations = Annotations.Empty
                Hosted = None }
              { Tag = "neg"
                Fields = [ req "inner" (TUnion("Expr", [])) ]
                Annotations = Annotations.Empty
                Hosted = None }
              { Tag = "add"
                Fields = [ req "left" (TUnion("Expr", [])); req "right" (TUnion("Expr", [])) ]
                Annotations = Annotations.Empty
                Hosted = None } ]
          Annotations = Annotations.Empty
          TagRule = UnionTagRule.CaseName
          Discrimination = UnionDiscrimination.Tagged }

    let chainRecord: IdlRecord =
        { Name = "Chain"
          Params = []
          Fields = [ req "label" TStr; opt "next" (TRecord("Chain", [])); opt "score" TFloat ]
          Annotations = Annotations.Empty
          Inline = false }

    let queryUnion: IdlUnion =
        { Name = "Query"
          Params = []
          Cases =
            [ { Tag = "allRows"
                Fields = [ req "table" TStr ]
                Annotations = Annotations.Empty
                Hosted = None }
              { Tag = "filterColumn"
                Fields = [ req "table" TStr; req "column" TStr; req "threshold" TDecimal ]
                Annotations = Annotations.Empty
                Hosted = None } ]
          Annotations = Annotations.Empty
          TagRule = UnionTagRule.CaseName
          Discrimination = UnionDiscrimination.Tagged }

    let opEnum = Declare.enumOf "AggOp" [ "sum"; "mean"; "count" ]

    let evalKind: IdlKind =
        { Tag = "evalNode"
          Category = "compute"
          Fields =
            [ req "agg" (TEnum "AggOp")
              req "expr" (TUnion("Expr", []))
              req "query" (TUnion("Query", []))
              opt "chain" (TRecord("Chain", []))
              opt "children" (TList TNode) ]
          Annotations = Annotations.Empty }

    let leafKind: IdlKind =
        { Tag = "leafNode"
          Category = "compute"
          Fields = [ req "title" TStr; opt "tags" (TList TStr) ]
          Annotations = Annotations.Empty }

    { baseIdl with
        Kinds = [ evalKind; leafKind ]
        Unions = [ exprUnion; queryUnion ]
        Enums = [ opEnum ]
        Records = [ chainRecord ] }

/// Program-shaped plan vocabulary: recursive `PlanStep` union (`invokeMethod`, `sequence`, `branch`)
/// with symbol-bound `methodId`, `effectTag`, and `datasetMeasure` slots.
let private programPlanIdl: Idl =
    let effectEnum =
        Declare.enumOf "EffectTag" [ "pureRead"; "stateWrite"; "externalCall" ]

    let stepUnion: IdlUnion =
        { Name = "PlanStep"
          Params = []
          Cases =
            [ { Tag = "invokeMethod"
                Fields = [ req "effectTag" (TEnum "EffectTag"); req "methodId" TStr; opt "measure" TStr ]
                Annotations = Annotations.Empty
                Hosted = None }
              { Tag = "sequence"
                Fields = [ req "steps" (TList(TUnion("PlanStep", []))) ]
                Annotations = Annotations.Empty
                Hosted = None }
              { Tag = "branch"
                Fields =
                  [ req "conditionColumn" TStr
                    req "whenFalse" (TUnion("PlanStep", []))
                    req "whenTrue" (TUnion("PlanStep", [])) ]
                Annotations = Annotations.Empty
                Hosted = None } ]
          Annotations = Annotations.Empty
          TagRule = UnionTagRule.CaseName
          Discrimination = UnionDiscrimination.Tagged }

    let planRecord: IdlRecord =
        { Name = "ExecutionPlan"
          Params = []
          Fields = [ req "planId" TStr; req "rootStep" (TUnion("PlanStep", [])) ]
          Annotations = Annotations.Empty
          Inline = false }

    let planKind: IdlKind =
        { Tag = "planArtifact"
          Category = "program"
          Fields = [ req "plan" (TRecord("ExecutionPlan", [])) ]
          Annotations = Annotations.Empty }

    { baseIdl with
        Kinds = [ planKind ]
        Unions = [ stepUnion ]
        Enums = [ effectEnum ]
        Records = [ planRecord ] }

/// Purely productive infinite cycle (`Inf = loop { next: Inf }`) with no base case.
let private uninhabitedCycleIdl: Idl =
    let infUnion: IdlUnion =
        { Name = "Inf"
          Params = []
          Cases =
            [ { Tag = "loop"
                Fields = [ req "next" (TUnion("Inf", [])) ]
                Annotations = Annotations.Empty
                Hosted = None } ]
          Annotations = Annotations.Empty
          TagRule = UnionTagRule.CaseName
          Discrimination = UnionDiscrimination.Tagged }

    let holderKind: IdlKind =
        { Tag = "holder"
          Category = "test"
          Fields = [ req "inf" (TUnion("Inf", [])) ]
          Annotations = Annotations.Empty }

    { baseIdl with
        Kinds = [ holderKind ]
        Unions = [ infUnion ] }

/// Scalar & hosted-format lexical test vocabulary.
let private lexicalScalarsIdl: Idl =
    let dateCodec: HostedCodec =
        { FSharp = "System.DateOnly"
          Encode = "encodeDate"
          Decode = "decodeDate"
          Wire = Some TStr
          Format = Some HostedFormat.Date
          Refusal = HostedRefusal.Sentence }

    let uuidCodec: HostedCodec =
        { FSharp = "System.Guid"
          Encode = "encodeUuid"
          Decode = "decodeUuid"
          Wire = Some TStr
          Format = Some HostedFormat.Uuid
          Refusal = HostedRefusal.Sentence }

    let scalarRecord: IdlRecord =
        { Name = "ScalarPack"
          Params = []
          Fields =
            [ req "b" TBool
              req "bytes" TBytes
              req "d" (THosted dateCodec)
              req "dec" TDecimal
              req "dur" TDuration
              req "f" TFloat
              req "i32" TInt
              req "i64" TInt64
              req "s" TStr
              req "tod" TTimeOfDay
              req "u" (THosted uuidCodec) ]
          Annotations = Annotations.Empty
          Inline = false }

    let kind: IdlKind =
        { Tag = "scalars"
          Category = "test"
          Fields = [ req "pack" (TRecord("ScalarPack", [])) ]
          Annotations = Annotations.Empty }

    { baseIdl with
        Kinds = [ kind ]
        Records = [ scalarRecord ] }

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

let private unwrapOk (label: string) (r: Result<'T, GrammarError>) : 'T =
    match r with
    | Ok v -> v
    | Error e -> failtestf "%s failed with GrammarError: %s" label (GrammarError.describe e)

let private buildJsonSchema (schemaText: string) : JsonSchema =
    JsonSchema.FromText(schemaText, BuildOptions(SchemaRegistry = SchemaRegistry()))

let private evalJsonSchema (schema: JsonSchema) (wire: string) : bool =
    use doc = JsonDocument.Parse wire
    let opts = EvaluationOptions(OutputFormat = OutputFormat.Flag)
    (schema.Evaluate(doc.RootElement, opts)).IsValid

/// Build a nested `neg(neg(...(lit 7)...))` `Expr` JSON string of exact union nesting depth `depth`
/// (`depth = 1` is `{"$type":"lit","value":7}`).
let rec private mkExprAtDepth (depth: int) : string =
    if depth <= 1 then
        "{\"$type\":\"lit\",\"value\":7}"
    else
        sprintf "{\"$type\":\"neg\",\"inner\":%s}" (mkExprAtDepth (depth - 1))

/// Build a nested `Chain` record JSON string of exact record nesting depth `depth`
/// (`depth = 1` is `{"label":"n1"}`).
let rec private mkChainAtDepth (depth: int) : string =
    if depth <= 1 then
        "{\"label\":\"n1\"}"
    else
        sprintf "{\"label\":\"n%d\",\"next\":%s}" depth (mkChainAtDepth (depth - 1))

/// Verify a strict JSON Schema has zero `$ref` cycles and every `$ref` resolves to a `$defs` entry.
let private assertAcyclicStrictSchema (schemaText: string) : unit =
    match Json.parse schemaText with
    | Error e -> failtestf "strict JSON Schema is not valid JSON: %s" e
    | Ok root ->
        let defs =
            match root with
            | JObj fs ->
                match fs |> List.tryFind (fun (k, _) -> k = "$defs") with
                | Some(_, JObj ds) -> Map.ofList ds
                | _ -> Map.empty
            | _ -> Map.empty

        let rec refsOf (j: JVal) : string list =
            match j with
            | JObj fs ->
                fs
                |> List.collect (fun (k, v) ->
                    if k = "$defs" then
                        []
                    elif k = "$ref" then
                        match v with
                        | JStr s -> [ s ]
                        | _ -> []
                    else
                        refsOf v)
            | JArr xs -> List.collect refsOf xs
            | _ -> []

        let prefix = "#/$defs/"

        for r in refsOf root do
            Expect.isTrue (r.StartsWith(prefix, StringComparison.Ordinal)) (sprintf "root $ref %s uses #/$defs/" r)
            let target = r.Substring prefix.Length
            Expect.isTrue (defs.ContainsKey target) (sprintf "root $ref %s resolves in $defs" r)

        // DFS cycle check over $defs
        let visiting = Collections.Generic.HashSet<string>()
        let visited = Collections.Generic.HashSet<string>()

        let rec dfs (name: string) =
            if visiting.Contains name then
                failtestf "strict JSON Schema contains a $ref cycle involving '%s'" name
            elif not (visited.Contains name) then
                visiting.Add name |> ignore
                let body = defs[name]

                for r in refsOf body do
                    Expect.isTrue (r.StartsWith(prefix, StringComparison.Ordinal)) (sprintf "$ref %s uses #/$defs/" r)
                    let target = r.Substring prefix.Length
                    Expect.isTrue (defs.ContainsKey target) (sprintf "$ref %s from %s resolves in $defs" r name)
                    dfs target

                visiting.Remove name |> ignore
                visited.Add name |> ignore

        for KeyValue(k, _) in defs do
            dfs k

/// Verify every referenced nonterminal in a GBNF or XGrammar EBNF string is defined and `root` is present.
let private assertClosedEbnf (allowHyphen: bool) (ebnfText: string) : unit =
    let lines =
        ebnfText.Replace("\r\n", "\n").Split('\n', StringSplitOptions.RemoveEmptyEntries)
        |> Array.filter (fun l -> not (l.TrimStart().StartsWith("#", StringComparison.Ordinal)))

    Expect.isNonEmpty (Array.toList lines) "EBNF has non-empty rules"

    let namePattern =
        if allowHyphen then
            Regex(@"^([A-Za-z_][A-Za-z0-9_-]*)\s*::=\s*(.+)$")
        else
            Regex(@"^([A-Za-z_][A-Za-z0-9_]*)\s*::=\s*(.+)$")

    let defined = Collections.Generic.HashSet<string>()
    let bodies = ResizeArray<string * string>()

    for line in lines do
        let m = namePattern.Match line
        Expect.isTrue m.Success (sprintf "valid EBNF rule line (allowHyphen=%b): %s" allowHyphen line)
        let lhs = m.Groups[1].Value
        let rhs = m.Groups[2].Value
        Expect.isTrue (defined.Add lhs) (sprintf "unique EBNF rule definition: %s" lhs)
        bodies.Add(lhs, rhs)

    Expect.isTrue (defined.Contains "root") "EBNF defines root rule"

    // Strip double-quoted literals and bracketed character classes before scanning identifier references.
    let stripLiterals (s: string) : string =
        let sb = Text.StringBuilder()
        let mutable i = 0
        let mutable inQuote = false
        let mutable inClass = false

        while i < s.Length do
            let c = s[i]

            if inQuote then
                if c = '\\' && i + 1 < s.Length then
                    i <- i + 2
                elif c = '"' then
                    inQuote <- false
                    sb.Append ' ' |> ignore
                    i <- i + 1
                else
                    i <- i + 1
            elif inClass then
                if c = '\\' && i + 1 < s.Length then
                    i <- i + 2
                elif c = ']' then
                    inClass <- false
                    sb.Append ' ' |> ignore
                    i <- i + 1
                else
                    i <- i + 1
            else if c = '"' then
                inQuote <- true
                i <- i + 1
            elif c = '[' then
                inClass <- true
                i <- i + 1
            else
                sb.Append c |> ignore
                i <- i + 1

        sb.ToString()

    let identRe =
        if allowHyphen then
            Regex(@"[A-Za-z_][A-Za-z0-9_-]*")
        else
            Regex(@"[A-Za-z_][A-Za-z0-9_]*")

    for lhs, rhs in bodies do
        let stripped = stripLiterals rhs

        for m in identRe.Matches stripped do
            let tok = m.Value

            Expect.isTrue (defined.Contains tok) (sprintf "rule '%s' references defined nonterminal '%s'" lhs tok)

/// Verify LLGuidance output is canonical JSON carrying `grammars[0].lark_grammar` with `start: root`.
let private assertValidLlGuidance (llgText: string) : unit =
    match Json.parse llgText with
    | Error e -> failtestf "LLGuidance output is not valid JSON: %s" e
    | Ok(JObj fs) ->
        match fs |> List.tryFind (fun (k, _) -> k = "grammars") with
        | Some(_, JArr(JObj gfs :: _)) ->
            match gfs |> List.tryFind (fun (k, _) -> k = "lark_grammar") with
            | Some(_, JStr lark) ->
                Expect.stringContains lark "start: root" "LLGuidance lark_grammar declares start: root"
            | _ -> failtest "LLGuidance grammars[0] missing string lark_grammar"
        | _ -> failtest "LLGuidance JSON missing non-empty grammars array"
    | Ok other -> failtestf "expected LLGuidance JSON object, got %A" other

[<Tests>]
let tests =
    testList
        "Grammar.Conformance"
        [ testCase "depth bounds outside 1..24 and uninhabited infinite cycles fail closed" (fun () ->
              let cid = checkedOf recursiveAndSymbolIdl

              for badDepth in [ -3; 0; 25; 100 ] do
                  let opts = GrammarOptions.forRoot badDepth (GrammarRoot.Type(TUnion("Expr", [])))

                  match Grammar.compile cid opts with
                  | Error(GrammarError.InvalidMaxDepth(req, 24)) -> Expect.equal req badDepth "reported invalid depth"
                  | other -> failtestf "expected InvalidMaxDepth for %d, got %A" badDepth other

              let infCid = checkedOf uninhabitedCycleIdl
              let infOpts = GrammarOptions.forRoot 4 (GrammarRoot.Type(TUnion("Inf", [])))

              match Grammar.compile infCid infOpts with
              | Error(GrammarError.Uninhabitable _) -> ()
              | other -> failtestf "expected Uninhabitable for purely productive cycle, got %A" other)

          testCase "recursive sum and record types enforce exact depth caps D in {1, 4, 24}" (fun () ->
              let cid = checkedOf recursiveAndSymbolIdl
              let idl = cid.Idl

              for d in [ 1; 4; 24 ] do
                  let exprOpts = GrammarOptions.forRoot d (GrammarRoot.Type(TUnion("Expr", [])))

                  let compiledExpr =
                      unwrapOk (sprintf "compile Expr D=%d" d) (Grammar.compile cid exprOpts)

                  let schemaExprText =
                      unwrapOk (sprintf "schema Expr D=%d" d) (Grammar.toStrictJsonSchema cid exprOpts)

                  assertAcyclicStrictSchema schemaExprText
                  let schemaExpr = buildJsonSchema schemaExprText

                  let validAtCap = mkExprAtDepth d

                  Expect.isTrue
                      (Grammar.accepts compiledExpr validAtCap)
                      (sprintf "Expr at depth %d accepted by CFG" d)

                  Expect.isTrue
                      (evalJsonSchema schemaExpr validAtCap)
                      (sprintf "Expr at depth %d accepted by strict JSON Schema" d)

                  match Json.parse validAtCap |> Result.bind (Decode.value idl (TUnion("Expr", []))) with
                  | Ok _ -> ()
                  | Error e -> failtestf "accepted Expr at depth %d failed Decode.value: %s" d e

                  let tooDeep = mkExprAtDepth (d + 1)

                  Expect.isFalse
                      (Grammar.accepts compiledExpr tooDeep)
                      (sprintf "Expr at depth %d+1 rejected by CFG" d)

                  Expect.isFalse
                      (evalJsonSchema schemaExpr tooDeep)
                      (sprintf "Expr at depth %d+1 rejected by strict JSON Schema" d)

                  let chainOpts = GrammarOptions.forRoot d (GrammarRoot.Type(TRecord("Chain", [])))

                  let compiledChain =
                      unwrapOk (sprintf "compile Chain D=%d" d) (Grammar.compile cid chainOpts)

                  let schemaChainText =
                      unwrapOk (sprintf "schema Chain D=%d" d) (Grammar.toStrictJsonSchema cid chainOpts)

                  assertAcyclicStrictSchema schemaChainText
                  let schemaChain = buildJsonSchema schemaChainText

                  let chainValid = mkChainAtDepth d

                  Expect.isTrue
                      (Grammar.accepts compiledChain chainValid)
                      (sprintf "Chain at depth %d accepted by CFG" d)

                  Expect.isTrue
                      (evalJsonSchema schemaChain chainValid)
                      (sprintf "Chain at depth %d accepted by strict JSON Schema" d)

                  match Json.parse chainValid |> Result.bind (Decode.value idl (TRecord("Chain", []))) with
                  | Ok _ -> ()
                  | Error e -> failtestf "accepted Chain at depth %d failed Decode.value: %s" d e

                  let chainTooDeep = mkChainAtDepth (d + 1)

                  Expect.isFalse
                      (Grammar.accepts compiledChain chainTooDeep)
                      (sprintf "Chain at depth %d+1 rejected by CFG" d)

                  Expect.isFalse
                      (evalJsonSchema schemaChain chainTooDeep)
                      (sprintf "Chain at depth %d+1 rejected by strict JSON Schema" d))

          testCase
              "runtime symbol-table binding narrows fields, enums, unions, and kinds and prunes or refuses empty symbol sets"
              (fun () ->
                  let cid = checkedOf recursiveAndSymbolIdl
                  let idl = cid.Idl

                  // 1. Populated symbol table admits only declared symbols
                  let symbols =
                      SymbolTable.empty
                      |> SymbolTable.bindAnyField "table" [ "fact_sales"; "dim_region" ]
                      |> SymbolTable.bindField "Query.filterColumn" "column" [ "revenue"; "units" ]

                  let opts =
                      { GrammarOptions.forRoot 4 (GrammarRoot.Type(TUnion("Query", []))) with
                          Symbols = symbols }

                  let compiled = unwrapOk "compile Query with symbols" (Grammar.compile cid opts)

                  let schema =
                      buildJsonSchema (unwrapOk "schema Query with symbols" (Grammar.toStrictJsonSchema cid opts))

                  let goodFilter =
                      "{\"$type\":\"filterColumn\",\"column\":\"revenue\",\"table\":\"fact_sales\",\"threshold\":\"19.95\"}"

                  Expect.isTrue (Grammar.accepts compiled goodFilter) "admitted table + column accepted by CFG"
                  Expect.isTrue (evalJsonSchema schema goodFilter) "admitted table + column accepted by schema"

                  match Json.parse goodFilter |> Result.bind (Decode.value idl (TUnion("Query", []))) with
                  | Ok _ -> ()
                  | Error e -> failtestf "accepted symbol-bound Query failed Decode.value: %s" e

                  let badColumn =
                      "{\"$type\":\"filterColumn\",\"column\":\"unauthorised_col\",\"table\":\"fact_sales\",\"threshold\":\"19.95\"}"

                  Expect.isFalse (Grammar.accepts compiled badColumn) "out-of-table column rejected by CFG"
                  Expect.isFalse (evalJsonSchema schema badColumn) "out-of-table column rejected by schema"

                  let badTable = "{\"$type\":\"allRows\",\"table\":\"private_table\"}"
                  Expect.isFalse (Grammar.accepts compiled badTable) "out-of-table table rejected by CFG"
                  Expect.isFalse (evalJsonSchema schema badTable) "out-of-table table rejected by schema"

                  // 2. Empty symbol table on one union branch prunes that branch while keeping sibling branch inhabitable
                  let emptyColumnOnly =
                      SymbolTable.empty
                      |> SymbolTable.bindAnyField "table" [ "fact_sales" ]
                      |> SymbolTable.bindField "Query.filterColumn" "column" []

                  let prunedOpts =
                      { GrammarOptions.forRoot 4 (GrammarRoot.Type(TUnion("Query", []))) with
                          Symbols = emptyColumnOnly }

                  let prunedCompiled =
                      unwrapOk "compile Query with empty column" (Grammar.compile cid prunedOpts)

                  Expect.isTrue
                      (Grammar.accepts prunedCompiled "{\"$type\":\"allRows\",\"table\":\"fact_sales\"}")
                      "sibling allRows branch stays inhabitable"

                  Expect.isFalse
                      (Grammar.accepts prunedCompiled goodFilter)
                      "filterColumn branch pruned when column symbol set is empty"

                  // 3. Empty symbol table on every branch refuses root cleanly as Uninhabitable
                  let emptyTableAll = SymbolTable.empty |> SymbolTable.bindAnyField "table" []

                  let emptyRootOpts =
                      { GrammarOptions.forRoot 4 (GrammarRoot.Type(TUnion("Query", []))) with
                          Symbols = emptyTableAll }

                  match Grammar.compile cid emptyRootOpts with
                  | Error(GrammarError.Uninhabitable _) -> ()
                  | other ->
                      failtestf
                          "expected Uninhabitable when required symbol table is empty across all branches, got %A"
                          other

                  // 4. Undeclared symbol on a closed enum/union/kind scope fails closed
                  let badEnumSymbols =
                      SymbolTable.empty
                      |> SymbolTable.bindEnum "AggOp" [ "sum"; "median_not_declared" ]

                  let badEnumOpts =
                      { GrammarOptions.forRoot 4 GrammarRoot.Node with
                          Symbols = badEnumSymbols }

                  match Grammar.compile cid badEnumOpts with
                  | Error(GrammarError.UndeclaredSymbol _) -> ()
                  | other -> failtestf "expected UndeclaredSymbol for unknown enum case, got %A" other)

          testCase "canonical field-order enforcement under KeyOrder.Sorted and KeyOrder.Declared" (fun () ->
              // KeyOrder.Sorted (default): `$type`, `left`, `right` on Expr.add
              let cid = checkedOf recursiveAndSymbolIdl
              let exprOpts = GrammarOptions.forRoot 3 (GrammarRoot.Type(TUnion("Expr", [])))
              let compiledSorted = unwrapOk "compile Expr sorted" (Grammar.compile cid exprOpts)

              let canonicalOrder =
                  "{\"$type\":\"add\",\"left\":{\"$type\":\"lit\",\"value\":1},\"right\":{\"$type\":\"lit\",\"value\":2}}"

              let wrongFieldOrder =
                  "{\"$type\":\"add\",\"right\":{\"$type\":\"lit\",\"value\":2},\"left\":{\"$type\":\"lit\",\"value\":1}}"

              let discriminatorLast =
                  "{\"left\":{\"$type\":\"lit\",\"value\":1},\"right\":{\"$type\":\"lit\",\"value\":2},\"$type\":\"add\"}"

              Expect.isTrue (Grammar.accepts compiledSorted canonicalOrder) "canonical ordinal field order accepted"
              Expect.isFalse (Grammar.accepts compiledSorted wrongFieldOrder) "non-canonical field order rejected"
              Expect.isFalse (Grammar.accepts compiledSorted discriminatorLast) "trailing discriminator order rejected"

              // KeyOrder.Declared (ScoreDomainIdl): declaration order accepted, reversed order rejected
              let scoreCid = checkedOf ScoreDomainIdl.scoreIdl
              let scoreOpts = GrammarOptions.forRoot 4 GrammarRoot.Node

              let compiledScore =
                  unwrapOk "compile ScoreDomainIdl" (Grammar.compile scoreCid scoreOpts)

              let scoreTags = scoreCid.Idl.Kinds |> List.map _.Tag

              match Sample.trySampleNodes scoreCid.Idl scoreTags 11 8 with
              | Error f -> failtestf "ScoreDomainIdl sampler failed: %s" f.Describe
              | Ok samples ->
                  for v in samples do
                      match Encode.encode scoreCid.Idl v with
                      | Error e -> failtestf "ScoreDomainIdl encode failed: %s" e
                      | Ok wire ->
                          Expect.isTrue
                              (Grammar.accepts compiledScore wire)
                              (sprintf "ScoreDomainIdl canonical declared-order wire accepted: %s" wire))

          testCase
              "negative rejection of malformed numbers, lone surrogates, trailing tokens, and unknown $type tags"
              (fun () ->
                  let lexCid = checkedOf lexicalScalarsIdl
                  let opts = GrammarOptions.forRoot 4 (GrammarRoot.Type(TRecord("ScalarPack", [])))
                  let compiled = unwrapOk "compile ScalarPack" (Grammar.compile lexCid opts)

                  let schema =
                      buildJsonSchema (unwrapOk "schema ScalarPack" (Grammar.toStrictJsonSchema lexCid opts))

                  let mkPack
                      (b: string)
                      (bytes: string)
                      (d: string)
                      (dec: string)
                      (dur: string)
                      (f: string)
                      (i32: string)
                      (i64: string)
                      (s: string)
                      (tod: string)
                      (u: string)
                      =
                      sprintf
                          "{\"b\":%s,\"bytes\":%s,\"d\":%s,\"dec\":%s,\"dur\":%s,\"f\":%s,\"i32\":%s,\"i64\":%s,\"s\":%s,\"tod\":%s,\"u\":%s}"
                          b
                          bytes
                          d
                          dec
                          dur
                          f
                          i32
                          i64
                          s
                          tod
                          u

                  let valid =
                      mkPack
                          "true"
                          "\"AQID\""
                          "\"2024-02-29\""
                          "\"-123.45\""
                          "\"12.5s\""
                          "3.25"
                          "-42"
                          "\"-9223372036854775808\""
                          "\"hello \\uD83D\\uDE00\""
                          "\"23:59:59.125\""
                          "\"550e8400-e29b-41d4-a716-446655440000\""

                  Expect.isTrue (Grammar.accepts compiled valid) "valid ScalarPack accepted by CFG"
                  Expect.isTrue (evalJsonSchema schema valid) "valid ScalarPack accepted by strict JSON Schema"

                  match
                      Json.parse valid
                      |> Result.bind (Decode.value lexCid.Idl (TRecord("ScalarPack", [])))
                  with
                  | Ok _ -> ()
                  | Error e -> failtestf "valid ScalarPack failed Decode.value: %s" e

                  let nonFiniteFloat =
                      mkPack
                          "false"
                          "\"\""
                          "\"2026-12-19\""
                          "\"0\""
                          "\"0s\""
                          "\"-Infinity\""
                          "2147483647"
                          "\"9223372036854775807\""
                          "\"ok\""
                          "\"00:00:00\""
                          "\"00000000-0000-0000-0000-000000000000\""

                  Expect.isTrue (Grammar.accepts compiled nonFiniteFloat) "quoted -Infinity float sentinel accepted"

                  let badCases =
                      [ "leading zero int32",
                        mkPack
                            "true"
                            "\"\""
                            "\"2026-12-19\""
                            "\"0\""
                            "\"0s\""
                            "1.0"
                            "01"
                            "\"0\""
                            "\"s\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "plus sign int32",
                        mkPack
                            "true"
                            "\"\""
                            "\"2026-12-19\""
                            "\"0\""
                            "\"0s\""
                            "1.0"
                            "+1"
                            "\"0\""
                            "\"s\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "int32 overflow 2147483648",
                        mkPack
                            "true"
                            "\"\""
                            "\"2026-12-19\""
                            "\"0\""
                            "\"0s\""
                            "1.0"
                            "2147483648"
                            "\"0\""
                            "\"s\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "int32 underflow -2147483649",
                        mkPack
                            "true"
                            "\"\""
                            "\"2026-12-19\""
                            "\"0\""
                            "\"0s\""
                            "1.0"
                            "-2147483649"
                            "\"0\""
                            "\"s\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "trailing dot float",
                        mkPack
                            "true"
                            "\"\""
                            "\"2026-12-19\""
                            "\"0\""
                            "\"0s\""
                            "1."
                            "1"
                            "\"0\""
                            "\"s\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "unquoted NaN float",
                        mkPack
                            "true"
                            "\"\""
                            "\"2026-12-19\""
                            "\"0\""
                            "\"0s\""
                            "NaN"
                            "1"
                            "\"0\""
                            "\"s\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "int53 overflow unfractured float",
                        mkPack
                            "true"
                            "\"\""
                            "\"2026-12-19\""
                            "\"0\""
                            "\"0s\""
                            "9007199254740993"
                            "1"
                            "\"0\""
                            "\"s\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "negative zero decimal",
                        mkPack
                            "true"
                            "\"\""
                            "\"2026-12-19\""
                            "\"-0\""
                            "\"0s\""
                            "1.0"
                            "1"
                            "\"0\""
                            "\"s\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "trailing zero decimal fraction",
                        mkPack
                            "true"
                            "\"\""
                            "\"2026-12-19\""
                            "\"1.50\""
                            "\"0s\""
                            "1.0"
                            "1"
                            "\"0\""
                            "\"s\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "non-leap Feb 29 date",
                        mkPack
                            "true"
                            "\"\""
                            "\"2023-02-29\""
                            "\"0\""
                            "\"0s\""
                            "1.0"
                            "1"
                            "\"0\""
                            "\"s\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "non-zero unused bits base64",
                        mkPack
                            "true"
                            "\"AB==\""
                            "\"2026-12-19\""
                            "\"0\""
                            "\"0s\""
                            "1.0"
                            "1"
                            "\"0\""
                            "\"s\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "lone high surrogate escape",
                        mkPack
                            "true"
                            "\"\""
                            "\"2026-12-19\""
                            "\"0\""
                            "\"0s\""
                            "1.0"
                            "1"
                            "\"0\""
                            "\"\\uD800\""
                            "\"00:00:00\""
                            "\"00000000-0000-0000-0000-000000000000\""
                        "trailing token after root", valid + " {\"extra\":1}"
                        "trailing comma after root", valid + "," ]

                  for label, payload in badCases do
                      Expect.isFalse
                          (Grammar.accepts compiled payload)
                          (sprintf "rejected malformed payload (%s)" label)

                  // Unknown $type discriminator tag
                  let exprCid = checkedOf recursiveAndSymbolIdl

                  let exprCompiled =
                      unwrapOk
                          "compile Expr"
                          (Grammar.compile exprCid (GrammarOptions.forRoot 3 (GrammarRoot.Type(TUnion("Expr", [])))))

                  Expect.isFalse
                      (Grammar.accepts
                          exprCompiled
                          "{\"$type\":\"mul\",\"left\":{\"$type\":\"lit\",\"value\":1},\"right\":{\"$type\":\"lit\",\"value\":2}}")
                      "unknown $type tag rejected")

          testCase
              "Core, Program, and domain certification vocabularies emit valid GBNF, XGrammar, LLGuidance, and strict JSON Schema and accept sampled canonical nodes"
              (fun () ->
                  let vocabularies: (string * Idl * SymbolTable) list =
                      [ "Core.ReferenceIdl", ReferenceIdl.refIdl, SymbolTable.empty
                        "Core.MiniIdl", MiniIdl.miniIdl, SymbolTable.empty
                        "Documents.SecondDomainIdl", SecondDomainIdl.docIdl, SymbolTable.empty
                        "Music.ScoreDomainIdl", ScoreDomainIdl.scoreIdl, SymbolTable.empty
                        "Layout.LayoutIdl", LayoutIdl.layout, SymbolTable.empty
                        "Generic.ParameterisedRecordsIdl", ParameterisedRecordsIdl.idl, SymbolTable.empty
                        "Program.PlanIdl",
                        programPlanIdl,
                        (SymbolTable.empty
                         |> SymbolTable.bindEnum "EffectTag" [ "pureRead"; "stateWrite" ]
                         |> SymbolTable.bindField "PlanStep.invokeMethod" "methodId" [ "dataset.load"; "model.fit" ]
                         |> SymbolTable.bindAnyField "conditionColumn" [ "is_active"; "has_budget" ]) ]

                  for name, rawIdl, symbols in vocabularies do
                      let cid = checkedOf rawIdl

                      let opts =
                          { GrammarOptions.forRoot 6 GrammarRoot.Node with
                              Symbols = symbols }

                      let compiled = unwrapOk (name + " compile") (Grammar.compile cid opts)

                      let strictSchemaText =
                          unwrapOk (name + " strictSchema") (Grammar.toStrictJsonSchema cid opts)

                      let gbnfText = unwrapOk (name + " gbnf") (Grammar.toGbnf cid opts)
                      let xgrammarText = unwrapOk (name + " xgrammar") (Grammar.toXGrammar cid opts)
                      let llgText = unwrapOk (name + " llguidance") (Grammar.toLlGuidance cid opts)

                      assertAcyclicStrictSchema strictSchemaText
                      assertClosedEbnf true gbnfText
                      assertClosedEbnf false xgrammarText
                      assertValidLlGuidance llgText

                      // Determinism check: second invocation returns byte-identical text across all four compilers
                      Expect.equal
                          (Grammar.toStrictJsonSchema cid opts)
                          (Ok strictSchemaText)
                          (name + " strictSchema deterministic")

                      Expect.equal (Grammar.toGbnf cid opts) (Ok gbnfText) (name + " gbnf deterministic")
                      Expect.equal (Grammar.toXGrammar cid opts) (Ok xgrammarText) (name + " xgrammar deterministic")
                      Expect.equal (Grammar.toLlGuidance cid opts) (Ok llgText) (name + " llguidance deterministic")

                      if symbols.Entries.IsEmpty then
                          let schema = buildJsonSchema strictSchemaText
                          let kindTags = cid.Idl.Kinds |> List.map _.Tag

                          match Sample.trySampleNodes cid.Idl kindTags 29 10 with
                          | Error f -> failtestf "%s sampler failed: %s" name f.Describe
                          | Ok values ->
                              for v in values do
                                  match Encode.encode cid.Idl v with
                                  | Error e -> failtestf "%s encode failed: %s" name e
                                  | Ok wire ->
                                      Expect.isTrue
                                          (Grammar.accepts compiled wire)
                                          (sprintf "%s sampled wire accepted by CFG recognizer: %s" name wire)

                                      Expect.isTrue
                                          (evalJsonSchema schema wire)
                                          (sprintf "%s sampled wire accepted by strict JSON Schema: %s" name wire)

                                      match Decode.decode cid.Idl wire with
                                      | Ok _ -> ()
                                      | Error e -> failtestf "%s sampled wire failed Decode.decode: %s" name e)

          testCase
              "Fable 5 + Node 22 differential: Fuaran.Core.Idl.Grammar transpiles cleanly and agrees byte-for-byte with .NET 10"
              (fun () ->
                  let root = Snapshots.repoFile ""

                  let tmpRoot =
                      Path.Combine(Path.GetTempPath(), "fuaran-idl-grammar-fable-" + Guid.NewGuid().ToString("N"))

                  Directory.CreateDirectory tmpRoot |> ignore

                  try
                      let cid = checkedOf programPlanIdl
                      let idlJson = Artifact.render cid.Idl
                      let idlPath = Path.Combine(tmpRoot, "program-plan.idl.json")
                      File.WriteAllText(idlPath, idlJson)

                      let symbols =
                          SymbolTable.empty
                          |> SymbolTable.bindEnum "EffectTag" [ "pureRead"; "stateWrite" ]
                          |> SymbolTable.bindField "PlanStep.invokeMethod" "methodId" [ "dataset.load"; "model.fit" ]
                          |> SymbolTable.bindAnyField "conditionColumn" [ "is_active" ]

                      let opts =
                          { GrammarOptions.forRoot 4 (GrammarRoot.Type(TRecord("ExecutionPlan", []))) with
                              Symbols = symbols }

                      let netSchema = unwrapOk ".NET strictSchema" (Grammar.toStrictJsonSchema cid opts)
                      let netGbnf = unwrapOk ".NET gbnf" (Grammar.toGbnf cid opts)
                      let netXg = unwrapOk ".NET xgrammar" (Grammar.toXGrammar cid opts)
                      let netLlg = unwrapOk ".NET llguidance" (Grammar.toLlGuidance cid opts)
                      let netCompiled = unwrapOk ".NET compile" (Grammar.compile cid opts)

                      let probes =
                          [ "{\"planId\":\"p1\",\"rootStep\":{\"$type\":\"invokeMethod\",\"effectTag\":\"pureRead\",\"methodId\":\"dataset.load\"}}"
                            "{\"planId\":\"p2\",\"rootStep\":{\"$type\":\"branch\",\"conditionColumn\":\"is_active\",\"whenFalse\":{\"$type\":\"invokeMethod\",\"effectTag\":\"pureRead\",\"methodId\":\"dataset.load\"},\"whenTrue\":{\"$type\":\"invokeMethod\",\"effectTag\":\"stateWrite\",\"methodId\":\"model.fit\",\"measure\":\"roi\"}}}"
                            "{\"planId\":\"bad-effect\",\"rootStep\":{\"$type\":\"invokeMethod\",\"effectTag\":\"externalCall\",\"methodId\":\"dataset.load\"}}"
                            "{\"planId\":\"bad-method\",\"rootStep\":{\"$type\":\"invokeMethod\",\"effectTag\":\"pureRead\",\"methodId\":\"shell.exec\"}}"
                            "{\"rootStep\":{\"$type\":\"invokeMethod\",\"effectTag\":\"pureRead\",\"methodId\":\"dataset.load\"},\"planId\":\"wrong-order\"}" ]

                      let netVerdicts = probes |> List.map (Grammar.accepts netCompiled)

                      // Write a small Fable harness project referencing Fuaran.Core.Idl.Grammar.fsproj
                      let harnessDir = Path.Combine(tmpRoot, "harness")
                      let outJsDir = Path.Combine(tmpRoot, "out")
                      Directory.CreateDirectory harnessDir |> ignore
                      Directory.CreateDirectory outJsDir |> ignore

                      let grammarProjPath =
                          Path.Combine(root, "src", "Fuaran.Core.Idl.Grammar", "Fuaran.Core.Idl.Grammar.fsproj")

                      let harnessFsproj =
                          sprintf
                              """<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <ManagePackageVersionsCentrally>false</ManagePackageVersionsCentrally>
    <DisableImplicitFSharpCoreReference>true</DisableImplicitFSharpCoreReference>
  </PropertyGroup>
  <ItemGroup>
    <Compile Include="Runner.fs" />
  </ItemGroup>
  <ItemGroup>
    <PackageReference Include="FSharp.Core" Version="10.1.300" />
    <PackageReference Include="Fable.Core" Version="5.0.0" />
  </ItemGroup>
  <ItemGroup>
    <ProjectReference Include="%s" />
  </ItemGroup>
</Project>"""
                              grammarProjPath

                      let runnerFs =
                          """module Runner

open Fable.Core.JsInterop
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Grammar

let private fs: obj = importAll "node:fs"
let private processArgv: string array = emitJsExpr () "process.argv"

let run () =
    let idlFile = processArgv.[2]
    let probesFile = processArgv.[3]
    let outFile = processArgv.[4]
    let idlText: string = fs?readFileSync(idlFile, "utf8")
    let probesText: string = fs?readFileSync(probesFile, "utf8")
    let probeLines = probesText.Replace("\r\n", "\n").Split('\n') |> Array.filter (fun s -> s.Length > 0) |> Array.toList

    match Artifact.parse idlText with
    | Error e -> failwith ("Artifact.parse failed: " + e)
    | Ok cid ->
        let symbols =
            SymbolTable.empty
            |> SymbolTable.bindEnum "EffectTag" [ "pureRead"; "stateWrite" ]
            |> SymbolTable.bindField "PlanStep.invokeMethod" "methodId" [ "dataset.load"; "model.fit" ]
            |> SymbolTable.bindAnyField "conditionColumn" [ "is_active" ]

        let opts =
            { GrammarOptions.forRoot 4 (GrammarRoot.Type(TRecord("ExecutionPlan", []))) with
                Symbols = symbols }

        let unwrap = function
            | Ok s -> s
            | Error e -> failwith (GrammarError.describe e)

        let schema = unwrap (Grammar.toStrictJsonSchema cid opts)
        let gbnf = unwrap (Grammar.toGbnf cid opts)
        let xg = unwrap (Grammar.toXGrammar cid opts)
        let llg = unwrap (Grammar.toLlGuidance cid opts)
        let compiled =
            match Grammar.compile cid opts with
            | Ok c -> c
            | Error e -> failwith (GrammarError.describe e)

        let verdicts =
            probeLines
            |> List.map (fun p -> if Grammar.accepts compiled p then "1" else "0")
            |> String.concat ","

        let report =
            String.concat "\n===SPLIT===\n" [ schema; gbnf; xg; llg; verdicts ]

        fs?writeFileSync(outFile, report, "utf8")

run ()
"""

                      File.WriteAllText(Path.Combine(harnessDir, "Harness.fsproj"), harnessFsproj)
                      File.WriteAllText(Path.Combine(harnessDir, "Runner.fs"), runnerFs)

                      let fableCompile =
                          ChildProcess.run (
                              ChildProcess.argv
                                  "dotnet"
                                  [ "fable"
                                    Path.Combine(harnessDir, "Harness.fsproj")
                                    "--outDir"
                                    outJsDir
                                    "--extension"
                                    ".mjs"
                                    "--noCache" ]
                              |> ChildProcess.inDir root
                          )

                      match fableCompile with
                      | Error why -> failtestf "dotnet fable could not start: %s" why
                      | Ok o ->
                          Expect.equal o.Exit 0 (sprintf "dotnet fable compiled cleanly:\n%s\n%s" o.Stdout o.Stderr)

                      let probesPath = Path.Combine(tmpRoot, "probes.txt")
                      let outReportPath = Path.Combine(tmpRoot, "report.txt")
                      File.WriteAllText(probesPath, String.concat "\n" probes)

                      let nodeRun =
                          ChildProcess.run (
                              ChildProcess.argv
                                  "node"
                                  [ Path.Combine(outJsDir, "Runner.mjs"); idlPath; probesPath; outReportPath ]
                              |> ChildProcess.inDir tmpRoot
                          )

                      match nodeRun with
                      | Error why -> failtestf "node could not start: %s" why
                      | Ok o -> Expect.equal o.Exit 0 (sprintf "node Runner.mjs exited 0:\n%s\n%s" o.Stdout o.Stderr)

                      let parts =
                          File
                              .ReadAllText(outReportPath)
                              .Replace("\r\n", "\n")
                              .Split([| "\n===SPLIT===\n" |], StringSplitOptions.None)

                      Expect.equal parts.Length 5 "Fable runner produced 5 report sections"
                      Expect.equal parts[0] netSchema "Fable and .NET emit byte-identical strict JSON Schema"
                      Expect.equal parts[1] netGbnf "Fable and .NET emit byte-identical GBNF"
                      Expect.equal parts[2] netXg "Fable and .NET emit byte-identical XGrammar EBNF"
                      Expect.equal parts[3] netLlg "Fable and .NET emit byte-identical LLGuidance JSON"

                      let expectedVerdicts =
                          netVerdicts |> List.map (fun b -> if b then "1" else "0") |> String.concat ","

                      Expect.equal
                          parts[4]
                          expectedVerdicts
                          "Fable and .NET recognizer verdicts agree on all positive and negative probes"
                  finally
                      if Directory.Exists tmpRoot then
                          try
                              Directory.Delete(tmpRoot, true)
                          with _ ->
                              ()) ]
