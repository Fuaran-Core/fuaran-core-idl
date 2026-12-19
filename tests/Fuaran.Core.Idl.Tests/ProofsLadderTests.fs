module Fuaran.Core.Tests.ProofsLadderTests

open System
open System.IO
open System.Text.Json
open System.Text.RegularExpressions
open Expecto

let private levels = set [ "proved"; "tested"; "assumed"; "policy" ]

let private classes =
    set
        [ "domain-obligation"
          "model-bridge"
          "premise"
          "host-premise"
          "witness-obligation" ]

let private textOf (e: JsonElement) : string =
    if e.ValueKind = JsonValueKind.String then
        e.GetString() |> Option.ofObj |> Option.defaultValue ""
    else
        ""

let private str (e: JsonElement) (name: string) : string option =
    match e.TryGetProperty name with
    | true, v when v.ValueKind = JsonValueKind.String -> Some(textOf v)
    | _ -> None

let private strings (e: JsonElement) (name: string) : string list =
    match e.TryGetProperty name with
    | true, v when v.ValueKind = JsonValueKind.Array -> [ for x in v.EnumerateArray() -> textOf x ]
    | _ -> []

let private agreesName = "Proofs.Ladder: proofs.json agrees with this tree"

let private goRedNames: string list =
    [ "a theorem that is not declared"
      "a level outside the closed set"
      "a case the family does not hold"
      "a family this tree does not hold"
      "a model off the roster"
      "an assumption with no class"
      "a document that does not exist"
      "an empty boundary" ]
    |> List.map (sprintf "Proofs.Ladder go-red: %s is refused")

let private casesOf (family: string) : string list option =
    match family with
    | "Proofs.Vocabulary" ->
        Some
            [ "every committed proofs/<M>.fst and <M>Proofs.fst IS a fresh generation from its certification vocabulary" ]
    | "Proofs.Ladder" -> Some(agreesName :: goRedNames)
    | "Grammar.Conformance" ->
        Some
            [ "depth bounds outside 1..24 and uninhabited infinite cycles fail closed"
              "recursive sum and record types enforce exact depth caps D in {1, 4, 24}"
              "runtime symbol-table binding narrows fields, enums, unions, and kinds and prunes or refuses empty symbol sets"
              "canonical field-order enforcement under KeyOrder.Sorted and KeyOrder.Declared"
              "negative rejection of malformed numbers, lone surrogates, trailing tokens, and unknown $type tags"
              "Core, Program, and domain certification vocabularies emit valid GBNF, XGrammar, LLGuidance, and strict JSON Schema and accept sampled canonical nodes"
              "Fable 5 + Node 22 differential: Fuaran.Core.Idl.Grammar transpiles cleanly and agrees byte-for-byte with .NET 10" ]
    | _ -> None

let check (root: string) (ladderText: string) : string list =
    let failures = ResizeArray<string>()
    let fail (s: string) = failures.Add s

    let exists (relative: string) =
        File.Exists(Path.Combine(root, relative.Replace('/', Path.DirectorySeparatorChar)))

    let roster =
        use doc =
            JsonDocument.Parse(File.ReadAllText(Path.Combine(root, "proofs", "modules.json")))

        [ for m in doc.RootElement.GetProperty("modules").EnumerateArray() ->
              textOf (m.GetProperty "module"), textOf (m.GetProperty "kind") ]

    use doc = JsonDocument.Parse ladderText
    let ladder = doc.RootElement

    if str ladder "kind" <> Some "proofs" then
        fail "the ladder's kind is not \"proofs\""

    if (str ladder "subject" |> Option.defaultValue "") = "" then
        fail "the ladder names no subject"

    let claims =
        match ladder.TryGetProperty "claims" with
        | true, c when c.ValueKind = JsonValueKind.Array -> [ for x in c.EnumerateArray() -> x ]
        | _ ->
            fail "the ladder has no claims array"
            []

    for duplicate in
        claims
        |> List.choose (fun c -> str c "id")
        |> List.countBy id
        |> List.filter (fun (_, n) -> n > 1)
        |> List.map fst do
        fail (sprintf "row id %s is not unique" duplicate)

    let namedModels = Collections.Generic.HashSet<string>()

    for c in claims do
        let id = str c "id" |> Option.defaultValue "<no id>"
        let level = str c "level" |> Option.defaultValue ""

        if not (levels.Contains level) then
            fail (sprintf "%s: level %A is not one of proved | tested | assumed | policy" id level)

        for fieldName in [ "statement"; "boundary" ] do
            if (str c fieldName |> Option.defaultValue "").Trim() = "" then
                fail (sprintf "%s: %s is empty" id fieldName)

        match c.TryGetProperty "evidence" with
        | false, _ -> fail (sprintf "%s: no evidence" id)
        | true, ev ->
            match level with
            | "proved" ->
                let model = str ev "model" |> Option.defaultValue ""

                if not (model.StartsWith "proofs/" && model.EndsWith ".fst" && exists model) then
                    fail (sprintf "%s: model %A is not a model under proofs/" id model)
                else
                    let moduleName = model.Substring(7, model.Length - 11)

                    if not (roster |> List.exists (fun (m, _) -> m = moduleName)) then
                        fail (sprintf "%s: model %s is not on the roster (proofs/modules.json)" id moduleName)

                    namedModels.Add moduleName |> ignore

                    let text =
                        File.ReadAllText(Path.Combine(root, model.Replace('/', Path.DirectorySeparatorChar)))

                    for name in (str ev "theorem" |> Option.toList) @ strings ev "supporting" do
                        if
                            not (Regex.IsMatch(text, sprintf "(?m)^(let rec |let |and |val )%s\\b" (Regex.Escape name)))
                        then
                            fail (sprintf "%s: %s is not a top-level declaration of %s" id name model)

                    if str ev "theorem" = None then
                        fail (sprintf "%s: a proved row names no theorem" id)

                match str ev "prover" with
                | Some prover when not (exists prover) -> fail (sprintf "%s: prover %A does not exist" id prover)
                | _ -> ()
            | "tested" ->
                let family = str ev "family" |> Option.defaultValue ""

                match casesOf family with
                | None -> fail (sprintf "%s: family %A is not one this tree holds" id family)
                | Some known ->
                    let rowCases = strings ev "cases"

                    if rowCases.IsEmpty then
                        fail (sprintf "%s: a tested row names no cases" id)

                    for rowCase in rowCases do
                        if not (List.contains rowCase known) then
                            fail (sprintf "%s: case %A is not in family %s" id rowCase family)

                for fieldName in [ "host"; "model"; "artifact" ] do
                    match str ev fieldName with
                    | Some path when not (exists path) -> fail (sprintf "%s: %s %A does not exist" id fieldName path)
                    | _ -> ()
            | "assumed" ->
                if (str ev "assumption" |> Option.defaultValue "").Trim() = "" then
                    fail (sprintf "%s: an assumed row states no assumption" id)

                if not (classes.Contains(str c "class" |> Option.defaultValue "")) then
                    fail (sprintf "%s: an assumed row's class is not one of the closed set" id)

                if (str c "closes" |> Option.defaultValue "").Trim() = "" then
                    fail (sprintf "%s: an assumed row does not say what closes it" id)
            | "policy" ->
                match str ev "document" with
                | Some d when exists d -> ()
                | d -> fail (sprintf "%s: document %A does not exist" id d)
            | _ -> ()

    for m, kind in roster do
        if kind = "generated" && m.EndsWith("Proofs", StringComparison.Ordinal) then
            if not (namedModels.Contains m) then
                fail (sprintf "generated proof model %s is on the roster and has no proved row" m)

    List.ofSeq failures

let private goesRed (what: string) (mutate: string -> string) =
    testCase (sprintf "Proofs.Ladder go-red: %s is refused" what) (fun () ->
        let root = Snapshots.repoFile ""
        let raw = File.ReadAllText(Path.Combine(root, "proofs.json"))
        let mutated = mutate raw
        Expect.notEqual mutated raw "the mutation took"
        Expect.isNonEmpty (check root mutated) "the checker refuses it")

[<Tests>]
let tests =
    testList
        "Proofs.Ladder"
        [ testCase agreesName (fun () ->
              let root = Snapshots.repoFile ""
              let raw = File.ReadAllText(Path.Combine(root, "proofs.json"))
              Expect.isEmpty (check root raw) "proofs.json agrees with this tree")
          goesRed "a theorem that is not declared" (fun t ->
              t.Replace("\"theorem\": \"rt_node\"", "\"theorem\": \"undeclared_rt_node\""))
          goesRed "a level outside the closed set" (fun t ->
              t.Replace("\"level\": \"policy\"", "\"level\": \"guessed\""))
          goesRed "a case the family does not hold" (fun t ->
              t.Replace(
                  "every committed proofs/<M>.fst and <M>Proofs.fst IS a fresh generation from its certification vocabulary",
                  "a vocabulary case nobody wrote"
              ))
          goesRed "a family this tree does not hold" (fun t ->
              t.Replace("\"family\": \"Proofs.Vocabulary\"", "\"family\": \"Proofs.Missing\""))
          goesRed "a model off the roster" (fun t ->
              t.Replace("\"model\": \"proofs/VocabularyProofs.fst\"", "\"model\": \"proofs/check.ps1\""))
          goesRed "an assumption with no class" (fun t -> t.Replace("\"class\": \"premise\"", "\"class\": \"hope\""))
          goesRed "a document that does not exist" (fun t ->
              t.Replace(
                  "\"document\": \"docs/decisions/0001-repository-cut.md\"",
                  "\"document\": \"docs/decisions/9999-missing.md\""
              ))
          goesRed "an empty boundary" (fun t ->
              Regex.Replace(
                  t,
                  "\"boundary\": \"[^\"]+\"",
                  "\"boundary\": \"\"",
                  RegexOptions.None,
                  TimeSpan.FromSeconds 5.0
              )) ]
