module Fuaran.Core.Tests.IdlContractDiffTests

open Expecto
open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types
open Fuaran.Core.Tests

// Revision 644 (DECISIONS.md D260.16, D260.18) — the IDL differ classifies a contract change. Every
// pair is `ContractsIdl.diffCases`, rendered through the real artifact, so the tests read the bytes a
// committed `idl.json` is made of. The same pairs are the differ vectors of
// `conformance/idl/contracts.json`.

let private rows (before: Idl) (after: Idl) : Classification list =
    match Diff.parse (Artifact.render before) None, Diff.parse (Artifact.render after) None with
    | Ok b, Ok a -> Diff.changes b a |> List.map Diff.classify
    | Error e, _
    | _, Error e -> failtestf "artifact did not read back: %s" e

let private verdictOf (before: Idl) (after: Idl) : Verdict =
    match Diff.ofArtifacts (Artifact.render before, None) (Artifact.render after, None) with
    | Ok v -> v
    | Error e -> failtestf "idl-diff: %s" e

let private case (name: string) : Idl * Idl =
    match ContractsIdl.diffCases |> List.tryFind (fun (n, _, _, _) -> n = name) with
    | Some(_, before, after, _) -> before, after
    | None -> failtestf "no differ case named %s" name

let private rowsOf (name: string) : Classification list = case name ||> rows

let private only (name: string) : Classification =
    match rowsOf name with
    | [ one ] -> one
    | other -> failtestf "%s: expected one row, got %d" name other.Length

[<Tests>]
let tests =
    testList
        "IdlContractDiff"
        [ testCase "every differ case is two valid vocabularies, and no name repeats" (fun _ ->
              let names = ContractsIdl.diffCases |> List.map (fun (n, _, _, _) -> n)
              Expect.equal (List.distinct names) names "the names are distinct"

              for (name, before, after, _) in ContractsIdl.diffCases do
                  Expect.isEmpty (Declare.errors before) (name + ": the revision before is valid")
                  Expect.isEmpty (Declare.errors after) (name + ": the revision after is valid"))

          testList
              "each case is the class it is declared"
              [ for (name, before, after, expected) in ContractsIdl.diffCases ->
                    testCase name (fun _ ->
                        Expect.equal
                            (Diff.classLabel (Diff.verdictClass (verdictOf before after)))
                            expected
                            (name + ": the verdict's class")) ]

          testCase "two vocabularies that differ only in a contract are no longer unchanged" (fun _ ->
              // The gap this closed: the differ read no `contracts`, so such a pair had no row.
              let before, after = case "method-removed"

              Expect.equal
                  { after with
                      Contracts = before.Contracts }
                  before
                  "the pair differs in its contracts alone"

              Expect.isNonEmpty (rows before after) "and the differ reports it")

          testCase "the classes the phase states: additive" (fun _ ->
              Expect.equal (only "method-added").Change (MethodAdded "orders.export") "a new method"
              Expect.equal (only "method-added").Severity Additive "is additive"

              match (only "argument-added-with-default").Change with
              | ArgumentAdded("orders.get", x) ->
                  Expect.equal x.Name "verbose" "the argument"
                  Expect.equal x.Presence.Class "omitDefault" "declared with a default"
              | other -> failtestf "unexpected row %A" other

              Expect.equal (only "argument-added-with-default").Severity Additive "is additive (D259)"
              Expect.equal (only "argument-added-optional").Severity Additive "an optional one too")

          testCase "the classes the phase states: breaking" (fun _ ->
              Expect.equal (only "method-removed").Change (MethodRemoved "orders.export") "a removed method"
              Expect.equal (only "method-removed").Severity BreakingWire "is breaking"
              Expect.equal (only "argument-type-changed").Severity BreakingWire "a changed type"
              Expect.equal (only "constraint-narrowed").Severity BreakingWire "a narrowed constraint"

              Expect.equal
                  (only "authority-added").Change
                  (MethodAuthorityChanged("orders.get", [ "reader" ], [ "reader"; "writer" ]))
                  "a widened authority requirement"

              Expect.equal (only "authority-added").Severity BreakingWire "is breaking"
              Expect.equal (only "argument-added-required").Severity BreakingWire "a required argument")

          testCase "a contract that arrives or leaves is one row, not a row per method" (fun _ ->
              Expect.equal (only "contract-added").Change (ContractAdded "probe") "added"
              Expect.equal (only "contract-removed").Change (ContractRemoved "probe") "removed")

          testCase "a reorder names the arguments both revisions carry, in both orders" (fun _ ->
              Expect.equal
                  (only "arguments-reordered").Change
                  (ArgumentsReordered("orders.list", [ "paging"; "limit"; "status" ], [ "status"; "limit"; "paging" ]))
                  "the reorder"

              // An argument that arrives in the middle moves nobody's relative order.
              let before, _ = case "unchanged"

              let after =
                  ContractsIdl.withMethod "list" (fun m ->
                      { m with
                          Arguments =
                              m.Arguments.[..0]
                              @ [ { ContractsIdl.arg "cursor" TStr with
                                      Opt = Optional } ]
                              @ m.Arguments.[1..] })

              match rows before after with
              | [ one ] ->
                  match one.Change with
                  | ArgumentAdded("orders.list", x) -> Expect.equal x.Name "cursor" "the arrival, and no reorder"
                  | other -> failtestf "unexpected row %A" other
              | other -> failtestf "expected one row, got %d" other.Length)

          testCase "a type that moves across an erased slot is undecided, never called a break" (fun _ ->
              let row = only "argument-type-across-erased-slot"
              Expect.equal row.Severity Unclassifiable "undecided"
              Expect.stringContains row.Rationale "json" "and the rationale names the slot")

          testCase "a constraint is ordered within its kind only" (fun _ ->
              Expect.equal (only "constraint-widened").Severity Additive "wider bounds admit every old value"
              Expect.equal (only "constraint-withdrawn").Severity Additive "no bound admits them too"
              Expect.equal (only "constraint-declared").Severity BreakingWire "a new bound may refuse one"

              // Bounds that neither contain the other, and a bound of another kind, are breaking.
              let before, _ = case "unchanged"

              let shifted =
                  ContractsIdl.withMethod "list" (fun m ->
                      { m with
                          Arguments =
                              m.Arguments
                              |> List.map (fun a ->
                                  if a.Name = "limit" then
                                      { a with
                                          Constraint = Some(ArgumentConstraint.IntBetween(10, 200)) }
                                  else
                                      a) })

              Expect.equal (rows before shifted |> List.map _.Severity) [ BreakingWire ] "overlapping bounds")

          testCase "the promises beside the types are graded in their own direction (D260.18)" (fun _ ->
              let graded (name: string) =
                  let row = only name

                  match row.Change with
                  | MethodPromiseChanged _ -> row.Severity
                  | other -> failtestf "%s: unexpected row %A" name other

              Expect.equal (graded "destination-gained") BreakingWire "a destination gained"
              Expect.equal (graded "destination-lost") Additive "a destination lost"
              Expect.equal (graded "idempotent-lost") BreakingWire "idempotent lost"
              Expect.equal (graded "idempotent-gained") Additive "idempotent gained"
              Expect.equal (graded "read-policy-changed") BreakingWire "any move of the read policy"
              Expect.equal (graded "rate-limit-declared") BreakingWire "a limit declared"
              Expect.equal (graded "rate-limit-tightened") BreakingWire "a limit tightened"
              Expect.equal (graded "rate-limit-loosened") Additive "a limit loosened"
              Expect.equal (graded "rate-limit-withdrawn") Additive "a limit withdrawn"
              Expect.equal (graded "record-gained") BreakingWire "a permission to record gained"
              Expect.equal (graded "record-withdrawn") Additive "a permission to record withdrawn"
              Expect.equal (graded "record-gained-and-withdrawn") BreakingWire "one half gained, the other withdrawn")

          testCase "a permission to record is graded by what was gained, half by half" (fun _ ->
              let move (before: bool * bool) (after: bool * bool) =
                  let recording (arguments: bool, result: bool) =
                      ContractsIdl.withMethod "get" (fun m ->
                          { m with
                              Record =
                                  { Arguments = arguments
                                    Result = result } })

                  match rows (recording before) (recording after) with
                  | [ row ] ->
                      match row.Change with
                      | MethodPromiseChanged("orders.get", MethodPromise.Record(b, a)) ->
                          Expect.equal (b, a) (before, after) "the row carries both revisions"
                          row.Severity
                      | other -> failtestf "unexpected row %A" other
                  | other -> failtestf "expected one row, got %d" other.Length

              let halves = [ false, false; true, false; false, true; true, true ]

              for before in halves do
                  for after in halves do
                      if before <> after then
                          let gained = (snd after && not (snd before)) || (fst after && not (fst before))

                          Expect.equal
                              (move before after)
                              (if gained then BreakingWire else Additive)
                              (sprintf "%A to %A" before after))

          testCase "what only the host reads is host surface, one row a fact" (fun _ ->
              Expect.equal
                  (only "description-changed").Change
                  (ContractHostFactChanged("method orders.get", "doc", "One order by its id.", "One order, by id."))
                  "a description"

              let facts =
                  rowsOf "audit-kind-changed"
                  |> List.map (fun r ->
                      match r.Change with
                      | ContractHostFactChanged(subject, fact, _, _) -> subject, fact, r.Severity
                      | other -> failtestf "unexpected row %A" other)

              Expect.equal facts [ "method orders.place", "auditKind", HostSurfaceOnly ] "the audit kind")

          testCase "a member the artifact omits at its default reads as that default" (fun _ ->
              // `export` writes `shape`; moving it to `call` omits the member, and the row names both.
              Expect.equal
                  (only "shape-changed").Change
                  (MethodShapeChanged("orders.export", "job", "call"))
                  "the omitted shape is `call`")

          testCase "a contract change moves no generated F# shape and obliges one contract row" (fun _ ->
              for (name, before, after, _) in ContractsIdl.diffCases do
                  for row in rows before after do
                      Expect.equal
                          (Diff.consequences row)
                          [ NoGeneratedShapeChange ]
                          (name + ": no F# is generated for a contract")

                      match Diff.obligations [] row with
                      | [ one ] -> Expect.stringContains one.Surface "contract" (name + ": the contract row")
                      | other -> failtestf "%s: expected one obligation, got %d" name other.Length)

          testCase
              "a consumer that ignores unknown members absorbs an argument it may leave out, and nothing else"
              (fun _ ->
                  let absorbed (name: string) =
                      rowsOf name |> List.forall Diff.absorbedWhenUnknownMembersIgnored

                  Expect.isTrue (absorbed "argument-added-optional") "an optional argument"
                  Expect.isTrue (absorbed "argument-added-with-default") "one with a default"
                  Expect.isFalse (absorbed "argument-added-required") "a required one is a break"
                  Expect.isFalse (absorbed "method-added") "a new method is not absorbed"
                  Expect.isFalse (absorbed "authority-removed") "nor is a loosened requirement") ]

// ---------------------------------------------------------------------------
// Revision 880 (DECISIONS.md D311) — a contract method's argument and result types are judged AS WRITTEN. A generic
// record restated with every reference rewritten moves no document; on a field it is host surface, on an argument or
// a result it stays breaking, because the capability projected from the method carries the written type and the
// seams that compare it across revisions refuse the restatement (a content pack, whose fingerprint is over the
// holes, refuses an argument only). A restated field inside a declaration the contract names moves none of them.
// ---------------------------------------------------------------------------

/// The one capability a vocabulary's one contract projects to.
let private capability (v: Idl) : Capability =
    ContractProjection.capabilities Placement.Server (checkedOf v)
    |> List.exactlyOne

/// What the three seams that compare projected spaces answer when an artefact made from `old` meets `now`.
type private Seams =
    {
        /// A pipeline written against `old`, read back from the wire, type-checked against `now`.
        Pipeline: Result<unit, PipelineError>
        /// A content pack minted against `old`, loaded into a registry holding `now`.
        Pack: Result<unit, PackLoadError>
        /// The ids a registry holding `now` answers to a search by `old`'s result type and holes.
        Search: string list
    }

let private seams (old: Capability) (now: Capability) : Seams =
    let space (r: Returns) =
        match r with
        | Returns.Value s -> s
        | Returns.Nothing -> failtest "the probe method answers a value"

    let hole = old.Signature.Holes |> List.exactlyOne

    let holeSpace =
        match hole.Kind with
        | ValueHole s -> s
        | other -> failtestf "the probe hole is a value hole, not %A" other

    // A source of the old hole's space feeding the hole; the call's output declared as the old result.
    let written: CapabilityPipeline =
        { Nodes =
            [ PipelineNode.Source("s", "input", holeSpace)
              PipelineNode.Invoke("n", old.Id, space old.Result, [ hole.Name, ArgSource.FromNode "s" ]) ] }

    let lookup: CapabilityLookup<unit> =
        { TryFind = (fun id -> if id = now.Id then Some now else None)
          Known = [ now.Id ]
          Policy = RegistryPolicy.none }

    let registry =
        match
            FunctionRegistry.empty<unit>
            |> FunctionRegistry.register (FunctionRegistry.entry now)
        with
        | Ok r -> r
        | Error e -> failtestf "the capability did not register: %A" e

    let pack: PackManifest =
        { PackId = "pack"
          Domain = "probe"
          PackVersion = 1
          Functions = [ ContentPack.pack "narrowed" Set.empty (FunctionRegistry.entry old) ] }

    let resultType =
        match space old.Result with
        | Document name -> name
        | _ -> None

    { Pipeline =
        CapabilityPipeline.decode (CapabilityPipeline.encode written)
        |> Result.mapError (failtestf "the pipeline did not read back: %s")
        |> Result.bind (CapabilityPipeline.typeCheck lookup)
      Pack = ContentPack.load pack registry |> Result.map ignore
      Search =
        FunctionRegistry.findBySignature
            Subsumes
            { ResultType = resultType
              Available = old.Signature.Holes }
            registry
        |> List.map _.Capability.Id }

/// The class label of a pair's verdict, and its rows by case name and severity.
let private graded (before: Idl) (after: Idl) : string * (string * Severity) list =
    let caseName (c: Change) =
        (Microsoft.FSharp.Reflection.FSharpValue.GetUnionFields(c, typeof<Change>) |> fst).Name

    Diff.classLabel (Diff.verdictClass (verdictOf before after)),
    rows before after |> List.map (fun r -> caseName r.Change, r.Severity)

[<Tests>]
let restatementTests =
    testList
        "Revision 880 — a contract's argument and result types are judged as written (D311)"
        [ testCase
              "the restated pair reads host surface on a field and breaking on an argument and on a result"
              (fun _ ->
                  let held (holder: bool -> Idl) = graded (holder false) (holder true)

                  let restatedOwnRows =
                      [ "FieldTypeRestated", HostSurfaceOnly; "FieldTypeRestated", HostSurfaceOnly ]

                  Expect.equal
                      (held ContractsIdl.restatedByField)
                      ("host-surface",
                       [ "RecordParamsChanged", HostSurfaceOnly; "FieldTypeRestated", HostSurfaceOnly ]
                       @ restatedOwnRows)
                      "on a field: the field and R's own members are restated"

                  Expect.equal
                      (held ContractsIdl.restatedByArgument)
                      ("breaking",
                       [ "RecordParamsChanged", HostSurfaceOnly ]
                       @ restatedOwnRows
                       @ [ "ArgumentTypeChanged", BreakingWire ])
                      "on an argument: R's members are restated, the argument's written type moved"

                  Expect.equal
                      (held ContractsIdl.restatedByResult)
                      ("breaking",
                       [ "RecordParamsChanged", HostSurfaceOnly ]
                       @ restatedOwnRows
                       @ [ "MethodResultChanged", BreakingWire ])
                      "on a result: likewise")

          testCase "each seam that compares projected spaces refuses a restated argument across revisions" (fun _ ->
              let old, now =
                  capability (ContractsIdl.restatedByArgument false), capability (ContractsIdl.restatedByArgument true)

              let across = seams old now

              match across.Pipeline with
              | Error(PipelineError.EdgeTypeMismatch("n", "a", _, _)) -> ()
              | other -> failtestf "the pipeline's edge into the restated hole: %A" other

              match across.Pack with
              | Error(SignatureVersionMismatch("pack", "restated.m", _, _)) -> ()
              | other -> failtestf "the pack minted against the old signature: %A" other

              Expect.isEmpty across.Search "a search with the old hole finds nothing"

              for v in [ old; now ] do
                  Expect.equal
                      (seams v v)
                      { Pipeline = Ok()
                        Pack = Ok()
                        Search = [ v.Id ] }
                      "one revision on both sides")

          testCase
              "the pipeline and the registry search refuse a restated result across revisions; a content pack does not read it"
              (fun _ ->
                  let old, now =
                      capability (ContractsIdl.restatedByResult false), capability (ContractsIdl.restatedByResult true)

                  let across = seams old now

                  match across.Pipeline with
                  | Error(PipelineError.PipelineOutputContradicts("n", "restated.m", _, _)) -> ()
                  | other -> failtestf "the call's output declared as the old result: %A" other

                  // A pack's fingerprint is over the signature, its holes, and a result is no hole: the pack loads.
                  Expect.equal across.Pack (Ok()) "the pack minted against the old signature still loads"
                  Expect.isEmpty across.Search "a search by the old result type finds nothing"

                  for v in [ old; now ] do
                      Expect.equal
                          (seams v v)
                          { Pipeline = Ok()
                            Pack = Ok()
                            Search = [ v.Id ] }
                          "one revision on both sides")

          testCase "a restated field inside a declaration the contract names moves no seam" (fun _ ->
              let before, after =
                  ContractsIdl.restatedInsideBox false, ContractsIdl.restatedInsideBox true

              Expect.equal (fst (graded before after)) "host-surface" "the classifier reads it restated"
              let old = capability before

              Expect.equal
                  (seams old (capability after))
                  { Pipeline = Ok()
                    Pack = Ok()
                    Search = [ old.Id ] }
                  "every seam accepts")

          testCase "drawn: a contract pair the classifier does not read as breaking moves no seam" (fun _ ->
              // `G`, a record or a union of one case, with parameters `[A; B]` or `[A; B; C]` and one to three members
              // (a parameter, a list of one, or a scalar), held ONLY by one method's argument and result, each at its
              // own drawn arguments. The revision after permutes the parameters with every reference rewritten,
              // retargets a member, redraws one reference's arguments, or permutes and then does one of the others.
              let rnd = System.Random 880
              let pick (xs: 'a list) = xs.[rnd.Next xs.Length]
              let scalars = [ TInt; TStr; TBool ]

              let vocabulary (asUnion: bool, pars: string list, members: IdlType list, argArgs, resArgs) : Idl =
                  let fields =
                      members
                      |> List.mapi (fun i t -> ContractsIdl.field (sprintf "m%d" i) t Required)

                  let refer args =
                      if asUnion then TUnion("G", args) else TRecord("G", args)

                  let g: IdlUnion =
                      { TagRule = UnionTagRule.CaseName
                        Name = "G"
                        Params = pars
                        Cases =
                          [ { Hosted = None
                              Tag = "Mk"
                              Fields = fields
                              Annotations = Annotations.Empty } ]
                        Annotations = Annotations.Empty
                        Discrimination = UnionDiscrimination.Tagged }

                  let r: IdlRecord =
                      { Name = "G"
                        Params = pars
                        Fields = fields
                        Annotations = Annotations.Empty
                        Inline = false }

                  { ContractsIdl.idl with
                      Kinds = []
                      Enums = []
                      Unions = (if asUnion then [ g ] else [])
                      Records = (if asUnion then [] else [ r ])
                      Contracts =
                          [ { Name = "restated"
                              Doc = None
                              Methods =
                                [ ContractsIdl.method
                                      "m"
                                      [ ContractsIdl.arg "a" (refer argArgs) ]
                                      (Some(refer resArgs))
                                      [ "anyone" ] ] } ] }

              let draw () =
                  let pars = if rnd.Next 2 = 0 then [ "A"; "B" ] else [ "A"; "B"; "C" ]

                  let memberType () =
                      match rnd.Next 4 with
                      | 0 -> pick scalars
                      | 1 -> TList(TVar(pick pars))
                      | _ -> TVar(pick pars)

                  let args () =
                      pars |> List.map (fun _ -> pick scalars)

                  rnd.Next 2 = 0, pars, List.init (1 + rnd.Next 3) (fun _ -> memberType ()), args (), args ()

              let permute (asUnion, pars: string list, members, argArgs: IdlType list, resArgs: IdlType list) =
                  let order = pars |> List.sortBy (fun _ -> rnd.Next())

                  let rewrite (args: IdlType list) =
                      let bound = List.zip pars args |> Map.ofList
                      order |> List.map (fun p -> bound[p])

                  asUnion, order, members, rewrite argArgs, rewrite resArgs

              let retarget (asUnion, pars, members: IdlType list, argArgs, resArgs) =
                  let i = rnd.Next members.Length

                  asUnion,
                  pars,
                  members |> List.mapi (fun j m -> if i = j then TVar(pick pars) else m),
                  argArgs,
                  resArgs

              let redraw (asUnion, pars: string list, members, argArgs, resArgs) =
                  let fresh () =
                      pars |> List.map (fun _ -> pick scalars)

                  if rnd.Next 2 = 0 then
                      asUnion, pars, members, fresh (), resArgs
                  else
                      asUnion, pars, members, argArgs, fresh ()

              let mutate spec =
                  match rnd.Next 6 with
                  | 0
                  | 1 -> permute spec
                  | 2 -> retarget spec
                  | 3 -> redraw spec
                  | 4 -> retarget (permute spec)
                  | _ -> redraw (permute spec)

              let draws = 300
              let mutable quiet = 0

              for _ in 1..draws do
                  let spec = draw ()
                  let before, after = vocabulary spec, vocabulary (mutate spec)

                  if fst (graded before after) <> "breaking" then
                      quiet <- quiet + 1
                      let old = capability before

                      Expect.equal
                          (seams old (capability after))
                          { Pipeline = Ok()
                            Pack = Ok()
                            Search = [ old.Id ] }
                          "every seam accepts"

              // Every draw holds `G` only through the contract, so every draw reaches it.
              Expect.isGreaterThan
                  quiet
                  (draws / 10)
                  "the draws reached pairs the classifier does not read as breaking") ]
