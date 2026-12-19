namespace Fuaran.Core.Idl.Grammar

/// Pure, total, chart-memoized reference CFG recognizer over `CompiledGrammar` (Fable-clean).
module internal Recognizer =

    let private charMatches (negated: bool) (ranges: CharRange list) (c: char) : bool =
        let code = int c
        let inAny = ranges |> List.exists (fun r -> code >= r.Lo && code <= r.Hi)
        if negated then not inAny else inAny

    let private startsWithAt (input: string) (pos: int) (lit: string) : bool =
        let m = lit.Length

        if pos + m > input.Length then
            false
        else
            let mutable ok = true
            let mutable i = 0

            while ok && i < m do
                if input[pos + i] <> lit[i] then ok <- false else i <- i + 1

            ok

    let private dedupSorted (xs: int list) : int list =
        match xs with
        | []
        | [ _ ] -> xs
        | _ -> xs |> List.distinct |> List.sort

    /// Evaluates whether `input` is in the language of `compiled`, returning `Ok ()` when the full input
    /// from index `0` to `input.Length` has a complete derivation from `compiled.RootRule`.
    let recognize (compiled: CompiledGrammar) (input: string) : Result<unit, RecognitionFailure> =
        if isNull input then
            Error { Offset = 0; Reason = "input is null" }
        else
            let n = input.Length
            let rulesArr = List.toArray compiled.Rules
            let ruleCount = rulesArr.Length

            let ruleIndexMap = rulesArr |> Array.mapi (fun idx r -> r.Name, idx) |> Map.ofArray

            let stride = n + 1
            let memo: int list option array = Array.create (ruleCount * stride) None
            let mutable furthest = 0

            let inline bumpFurthest (p: int) =
                if p > furthest then
                    furthest <- p

            let rec evalRule (ruleIdx: int) (pos: int) : int list =
                let slot = ruleIdx * stride + pos

                match memo[slot] with
                | Some cached -> cached
                | None ->
                    // Guard against unexpected cycle by seeding [] before evaluation
                    memo[slot] <- Some []
                    let res = evalExpr rulesArr[ruleIdx].Body pos
                    memo[slot] <- Some res
                    res

            and evalExpr (expr: CfgExpr) (pos: int) : int list =
                bumpFurthest pos

                match expr with
                | CfgExpr.EmptySeq -> [ pos ]
                | CfgExpr.Literal lit ->
                    if startsWithAt input pos lit then
                        let next = pos + lit.Length
                        bumpFurthest next
                        [ next ]
                    else
                        []
                | CfgExpr.CharClass(negated, ranges) ->
                    if pos < n && charMatches negated ranges input[pos] then
                        let next = pos + 1
                        bumpFurthest next
                        [ next ]
                    else
                        []
                | CfgExpr.Ref name ->
                    match Map.tryFind name ruleIndexMap with
                    | Some idx -> evalRule idx pos
                    | None -> []
                | CfgExpr.Opt inner ->
                    let innerEnds = evalExpr inner pos
                    dedupSorted (pos :: innerEnds)
                | CfgExpr.Alt branches -> branches |> List.collect (fun b -> evalExpr b pos) |> dedupSorted
                | CfgExpr.Seq items ->
                    let rec step (positions: int list) (rem: CfgExpr list) : int list =
                        match rem with
                        | [] -> positions
                        | _ when List.isEmpty positions -> []
                        | head :: tail ->
                            let nextPositions =
                                positions |> List.collect (fun p -> evalExpr head p) |> dedupSorted

                            step nextPositions tail

                    step [ pos ] items
                | CfgExpr.Star inner ->
                    let mutable visited: Set<int> = Set.singleton pos
                    let mutable frontier: int list = [ pos ]

                    while not frontier.IsEmpty do
                        let nextBatch =
                            frontier
                            |> List.collect (fun p -> evalExpr inner p)
                            |> List.filter (fun np -> np > pos && not (visited.Contains np))
                            |> dedupSorted

                        for np in nextBatch do
                            visited <- visited.Add np

                        frontier <- nextBatch

                    Set.toList visited
                | CfgExpr.Plus inner ->
                    let firstEnds = evalExpr inner pos |> dedupSorted

                    if firstEnds.IsEmpty then
                        []
                    else
                        let mutable visited: Set<int> = Set.ofList firstEnds
                        let mutable frontier: int list = firstEnds

                        while not frontier.IsEmpty do
                            let nextBatch =
                                frontier
                                |> List.collect (fun p -> evalExpr inner p)
                                |> List.filter (fun np -> not (visited.Contains np))
                                |> dedupSorted

                            for np in nextBatch do
                                visited <- visited.Add np

                            frontier <- nextBatch

                        Set.toList visited

            match Map.tryFind compiled.RootRule ruleIndexMap with
            | None ->
                Error
                    { Offset = 0
                      Reason = sprintf "compiled grammar has no root rule '%s'" compiled.RootRule }
            | Some rootIdx ->
                let ends = evalRule rootIdx 0

                if List.contains n ends then
                    Ok()
                else
                    match ends |> List.filter (fun e -> e < n) |> List.sortDescending with
                    | prefixEnd :: _ when prefixEnd > 0 ->
                        Error
                            { Offset = prefixEnd
                              Reason =
                                sprintf
                                    "unexpected trailing token at offset %d after complete root JSON value"
                                    prefixEnd }
                    | _ ->
                        Error
                            { Offset = furthest
                              Reason = sprintf "grammar rejected payload at offset %d of %d" furthest n }
