module Fuaran.Core.Tests.SiblingCorpus

open System
open System.IO
open Fuaran.Core

// ---------------------------------------------------------------------------
// Where the shared wire-format conformance corpus is, and what happens when it
// is not there.
//
// Revision 130. Two suites certify against that corpus — the `laws/` transform
// vectors (LawVectorTests) and the `nodes/` drift guard (IdlSpikeTests) — and
// each used to find it by CLIMBING from `Directory.GetCurrentDirectory()` and
// `AppContext.BaseDirectory`, then skipping by name when the climb found
// nothing. Both halves of that were wrong, and they compounded.
//
//   * The CLIMB starts wherever the binary happens to be running. From this
//     repository's main working tree it reaches the corpus checked out
//     alongside; from a LINKED WORKTREE of the same repository it never does,
//     because a worktree sits somewhere else entirely. So the same commit
//     either certified against the corpus or did not, decided by which
//     checkout ran it.
//   * The SKIP made that invisible. Four worktree gates reported green over a
//     corpus none of them had read, and the first run that actually compared
//     was one in the main tree — where the comparison failed, hours later,
//     attached to a change that had not caused it.
//
// So the anchor is the repository's MAIN working tree, as git itself reports it
// (`rev-parse --git-common-dir`, whose parent is the main tree whichever
// worktree asks the question), and an absent corpus FAILS, naming every path
// tried and the remedy. A skip is still reachable — the corpus is a separate
// repository and a contributor on a bare clone may legitimately not have it —
// but only by ASKING for it, and the skip then prints the variable by name and
// says that nothing was compared.
//
// Revision 172 inverted which side is asked for. The families Core itself EMITS —
// `laws/capability-laws.json` and `apply/` (and `laws/transform-laws.json` until
// Revision 258 moved it to the compute repository) — are committed in this repository
// (`conformance/`, see OwnedConformance) and the default suite reads them from
// there, so the suite is self-contained and a machine holding only this
// repository is green. What still wants the LIVE corpus is a different question
// — are the corpus's copies of those files fresh, and does the model still agree
// with production over the domain's own fixture pools (`nodes/`, `ops/`, `dag/`,
// `idl.json`) — and that leg is OPT-IN: `FUARAN_CORE_CORPUS_FRESHNESS=1` asks for
// it (CI does), and once asked for, an absent corpus FAILS exactly as Revision 130
// decided. D31 is preserved on the leg it was written for rather than imposed on
// a suite that no longer needs the corpus to certify Core's own contracts. The
// old blanket opt-out `FUARAN_CORE_SKIP_CORPUS` is retired: with nothing left to
// skip by default there is nothing for it to say.
//
// Revision 216 narrows what the ask decides, for the COPY-FRESHNESS legs only. The
// resolution below reads the ask FIRST and consults nothing when it is unset,
// which is right for a leg that certifies against the domain's own fixture pools
// — a machine without the corpus genuinely cannot run it. It is wrong for a leg
// that asks whether a copy of a file THIS repository emits is stale, because
// that leg is then silent on a machine with the corpus sitting right there. So
// `Freshness` at the foot of this file is decided by PRESENCE, and the ask
// decides only whether a finding is FATAL. Everything else keeps `Resolution`.
// ---------------------------------------------------------------------------

/// Names an existing corpus checkout explicitly — the form CI uses, and the one the
/// documentation hands a contributor whose clone is not beside this repository.
[<Literal>]
let dirVariable = "FUARAN_CORE_CORPUS_DIR"

/// The documented opt-IN. Set (to anything non-blank) it asks for the comparison; unset, every
/// leg that reads the shared corpus THROUGH `Resolution` reports itself NOT ASKED FOR, by this
/// name, and the suite certifies Core's own committed vectors alone. CI sets it, so every push
/// still compares against the corpus — at the commit `copies.json` pins (Revision 394).
///
/// Since Revision 216 this is no longer what decides whether a COPY-FRESHNESS leg speaks — see
/// `Freshness` at the foot of this file. There it decides only whether a finding is fatal.
[<Literal>]
let askVariable = "FUARAN_CORE_CORPUS_FRESHNESS"

/// The corpus's own public repository — quoted in the remedy so the reader of a failing
/// gate is told the command rather than sent looking for it.
[<Literal>]
let cloneUrl = "https://github.com/fuaran-ui/fuaran-ui-specification.git"

/// The directory name every consumer of this corpus resolves it under. The directory name
/// is the interface; the repository name is not.
[<Literal>]
let directoryName = "wire-format-fixtures"

/// What to do about it — carried on every failure path, because the only useful thing a
/// resolution failure can do is tell you which directory to fix.
let remedy =
    String.concat
        "\n"
        [ sprintf "  Clone the corpus beside this checkout:  git clone %s %s" cloneUrl directoryName
          "  (run in the parent of the repository root, or inside the repository root — both are found),"
          sprintf "  or point %s at an existing clone." dirVariable
          sprintf
              "  This leg runs only when %s is set; unset it to run the self-contained suite, which reads Core's own committed conformance/ vectors and needs no corpus."
              askVariable ]

/// The three outcomes, with no fourth in which a leg quietly does nothing.
type Resolution =
    /// The corpus root — the directory holding `manifest.json` and the family directories.
    | Found of root: string
    /// The live-corpus leg was not asked for (`askVariable` unset); the reason names the
    /// variable and says that nothing was compared. Consumers SKIP on this, by name.
    | NotAsked of why: string
    /// Asked for, and no corpus. The reason names the paths tried and the remedy; consumers
    /// FAIL on this.
    | Absent of why: string

/// Why `root` is not the wire-format conformance corpus carrying `family`, or `None` when it
/// is.
///
/// Anchored on what the corpus's own `manifest.json` DECLARES rather than on a substring of
/// its prose — the Revision 129 lesson, that a containment probe cannot tell "this IS that" from
/// "this MENTIONS that". The corpus is a separate repository which declares no `kind` member,
/// so the identity available is the shape of the index it does declare: the `schema` and `idl`
/// documents it publishes, with the requested family directory beside them.
let fault (family: string) (root: string) : string option =
    let manifest = Path.Combine(root, "manifest.json")

    let expected =
        sprintf
            "the corpus root carries a manifest.json declaring \"schema\" and \"idl\", with a %s/ family beside it"
            family

    let read =
        try
            if File.Exists manifest then
                Ok(File.ReadAllText manifest)
            else
                Error "no manifest.json"
        with e ->
            Error("manifest.json could not be read: " + e.Message)

    match read with
    | Error why -> Some(sprintf "%s at '%s' (%s)" why manifest expected)
    | Ok text ->
        match Json.parse text with
        | Error e -> Some(sprintf "manifest.json at '%s' is not JSON (%s); %s" manifest e expected)
        | Ok(JObj fields) ->
            let declared name =
                fields
                |> List.exists (function
                    | k, JStr _ -> k = name
                    | _ -> false)

            match [ "schema"; "idl" ] |> List.filter (declared >> not) with
            | [] ->
                if Directory.Exists(Path.Combine(root, family)) then
                    None
                else
                    Some(sprintf "'%s' is the corpus, but it carries no %s/ directory" root family)
            | missing ->
                Some(
                    sprintf
                        "manifest.json at '%s' declares no %s member; %s"
                        manifest
                        (missing |> List.map (sprintf "\"%s\"") |> String.concat " / ")
                        expected
                )
        | Ok _ -> Some(sprintf "manifest.json at '%s' is not a JSON object; %s" manifest expected)

/// Run git in `workingDir` through the suite's one git helper (`ChildProcess.git`), its output
/// trimmed — every question asked here has a one-line answer.
let private git (workingDir: string) (arguments: string) : Result<string, string> =
    ChildProcess.git workingDir arguments |> Result.map _.Trim()

/// Every place a corpus is looked for beneath one anchor, in the order tried: under the
/// language's own directory, which is where this workspace keeps it, and beside the
/// repository itself (a plain side-by-side clone, and the in-repository clone CI makes).
let private candidatesUnder (anchor: string) : string list =
    Repo.ancestors anchor 12
    |> List.collect (fun dir ->
        [ Path.Combine(dir, "Fuaran-UI", directoryName)
          Path.Combine(dir, directoryName) ])

/// The corpus root beneath `anchor`, or why not — with the anchoring itself decided by the
/// caller and described in `how`, so a failure says where it looked as well as what it wanted.
///
/// A directory of the right NAME that is not the corpus does not end the search: the next
/// candidate is tried, and only if none of them is the corpus are the faults reported
/// together. What is never done is passing over the whole set in silence.
let underAnchor (family: string) (anchor: string) (how: string) : Result<string, string> =
    let tried = candidatesUnder anchor
    let existing = tried |> List.filter Directory.Exists

    let listed (paths: string list) =
        paths |> List.map (fun p -> "\n  " + p) |> String.concat ""

    match existing |> List.tryFind (fun p -> (fault family p).IsNone) with
    | Some root -> Ok root
    | None ->
        match existing with
        | [] ->
            Error(
                sprintf
                    "the %s conformance corpus was not found — the %s/ comparison cannot run.\nAnchored at %s; tried:%s\n%s"
                    directoryName
                    family
                    how
                    (listed tried)
                    remedy
            )
        | present ->
            let faults =
                present
                |> List.map (fun p -> "\n  " + (fault family p |> Option.defaultValue "(no fault)"))
                |> String.concat ""

            Error(
                sprintf
                    "a directory named %s was found but is not the conformance corpus carrying %s/.\nAnchored at %s; found:%s\nand:%s\n%s"
                    directoryName
                    family
                    how
                    (listed present)
                    faults
                    remedy
            )

/// The corpus root as the ANCHORED lookup finds it from `from` — the mechanism the override
/// and the opt-out sit in front of. Public so the anchoring can be proved from a second
/// worktree of this repository without the environment deciding the answer.
let anchoredFrom (family: string) (from: string) : Result<string, string> =
    let anchor, how =
        match Repo.mainTreeFrom from with
        | Ok tree ->
            tree,
            sprintf
                "the repository's main working tree, '%s' (git rev-parse --git-common-dir, asked from '%s')"
                tree
                from
        | Error why ->
            let cwd = Directory.GetCurrentDirectory()

            cwd, sprintf "the current directory, '%s' — git could not say where the main working tree is (%s)" cwd why

    underAnchor family anchor how

/// The lookup itself, with the ask IMPLIED: the explicit directory when one is named, else the
/// anchored search. This is what a COMMAND uses — `render fstar` reads the pinned corpus because
/// the operator ran it, and an invocation is its own ask — and what `resolveWith` puts the
/// opt-in gate in front of for the test legs.
let locateWith (dirValue: string option) (family: string) (from: string) : Result<string, string> =
    match dirValue with
    | Some ovr when not (String.IsNullOrWhiteSpace ovr) ->
        match fault family ovr with
        | None -> Ok ovr
        | Some why ->
            Error(
                sprintf
                    "%s is set to '%s', which is not the conformance corpus: %s.\nUnset it to anchor at the repository's main working tree instead.\n%s"
                    dirVariable
                    ovr
                    why
                    remedy
            )
    | _ -> anchoredFrom family from

/// The corpus this run certifies `family` against, or the reason there is none — decided from
/// the two variables' VALUES rather than the process environment, so the gate can be proved in
/// both directions without a test mutating the environment beside its neighbours.
///
/// The order is the point: the ask is read FIRST, and a leg that was not asked for consults
/// nothing — not the override, not git, not the filesystem — so a checkout with no corpus
/// anywhere is green by construction rather than by every candidate path happening to miss.
let resolveWith (askValue: string option) (dirValue: string option) (family: string) (from: string) : Resolution =
    match askValue with
    | Some asked when not (String.IsNullOrWhiteSpace asked) ->
        match locateWith dirValue family from with
        | Ok root -> Found root
        | Error why -> Absent why
    | _ ->
        NotAsked(
            sprintf
                "%s is not set — the live-corpus %s/ leg was NOT ASKED FOR and nothing was compared against the shared corpus; Core's own committed conformance/ vectors were certified by the default suite. Set %s=1 to run this leg (CI does)."
                askVariable
                family
                askVariable
        )

let private env (name: string) : string option =
    match Environment.GetEnvironmentVariable name with
    | null -> None
    | v -> Some v

/// `resolveWith` over the process environment.
let resolveFrom (family: string) (from: string) : Resolution =
    resolveWith (env askVariable) (env dirVariable) family from

/// Resolved with git asked from the test binary's own directory — the place the QUESTION is
/// asked from, never the place the search starts. `AppContext.BaseDirectory` sits inside
/// whichever worktree is running, which is exactly why it cannot be the anchor.
let resolve (family: string) : Resolution =
    resolveFrom family AppContext.BaseDirectory

/// The lookup with the ask implied, from the test binary's own directory — for commands.
let locate (family: string) : Result<string, string> =
    locateWith (env dirVariable) family AppContext.BaseDirectory

// ---------------------------------------------------------------------------
//  Revision 216 — what a COPY-FRESHNESS leg needs, which `Resolution` cannot say.
// ---------------------------------------------------------------------------
//  `transform-laws.json` (this repository's until Revision 258; `capability-laws.json` has the same
//  shape) carries a `kitVersion` stamp DERIVED from `<Version>`, and the corpus
//  repository holds a declared byte copy of it. So EVERY move of `<Version>` restales that copy,
//  in a different repository — and the leg that notices consulted the ask first, found it unset,
//  and consulted nothing else. On 2026-09-21 that ran three times in one day: a version moved, the
//  local gate was green, and `main` went red on the next push from a run belonging to someone else.
//
//  A leg that certifies against the domain's own fixture pools is genuinely unrunnable without the
//  corpus, so the ask belongs in front of it. A leg that asks whether a copy of a file THIS
//  repository emits is stale is different in kind: when the corpus is sitting beside the checkout,
//  the comparison costs a file read and the answer is one a session needs before it pushes. So
//  here the ask decides only FATALITY, never whether the question is asked.

/// Whether a copy-freshness leg can run, and what a finding against it costs.
type Freshness =
    /// A corpus is present and the copy can be compared. `fatal` is the ask: set, a finding fails
    /// the run (CI); unset, it is reported and the run continues.
    | Compare of root: string * fatal: bool
    /// There is no corpus to compare against — said by name, never passed over in silence (the
    /// same rule that governs an unreachable sibling copy elsewhere in the workspace: "nothing to
    /// check" must not read as "everything checked"). `fatal` when the leg was asked for, which
    /// is D31 unchanged: once asked for, an absent corpus FAILS.
    | NotChecked of why: string * fatal: bool

/// `Freshness` from the two variables' VALUES rather than the process environment, so both
/// directions are provable without a test mutating the environment beside its neighbours.
///
/// Note the order, and that it is the reverse of `resolveWith`'s on purpose: the corpus is looked
/// for FIRST, and the ask is consulted only to grade what was found.
let freshnessWith (askValue: string option) (dirValue: string option) (family: string) (from: string) : Freshness =
    let fatal =
        match askValue with
        | Some asked when not (String.IsNullOrWhiteSpace asked) -> true
        | _ -> false

    match locateWith dirValue family from, fatal with
    | Ok root, _ -> Compare(root, fatal)
    | Error why, true -> NotChecked(why, true)
    | Error why, false ->
        NotChecked(
            sprintf
                "the %s/ copy was NOT CHECKED — there is no corpus checkout to compare it against, so nothing was compared.\n%s\nThis is not a failure here: %s is unset, so an absent corpus is REPORTED. CI sets it, and there an absent corpus FAILS."
                family
                why
                askVariable,
            false
        )

/// `freshnessWith` over the process environment.
let freshnessFrom (family: string) (from: string) : Freshness =
    freshnessWith (env askVariable) (env dirVariable) family from

/// Resolved with git asked from the test binary's own directory, as `resolve` is.
let freshness (family: string) : Freshness =
    freshnessFrom family AppContext.BaseDirectory

// ---------------------------------------------------------------------------
//  Revision 394 — the corpus is a PINNED build input.
// ---------------------------------------------------------------------------
//  Until this phase every workflow checked the corpus out with no `ref:`, at whatever its default
//  branch held at that moment, so a corpus push — a re-stamp, a vector re-sync — could red this
//  repository's `main` with no commit here, and a corpus regression could be certified against by
//  accident. The corpus is now a SHA this repository chose: the `corpus` record of `copies.json`
//  names it, every workflow checkout reads it (`.github/scripts/corpus-pin.ps1`), and moving it is a
//  deliberate act committed with the change that needs it (docs/conformance-corpus.md, "Bumping the
//  pin"; DECISIONS.md D126).
//
//  The suite reads the SAME record, and when the corpus it is about to read is not at it, says so
//  with both SHAs — so a red corpus leg is attributed to the side that moved. The direction decides
//  the grade: a clone AHEAD of the pin is the normal state while a corpus change is in flight, and is
//  a warning; a clone that does not contain the pin is certifying against something older than (or
//  beside) what CI certifies against, and FAILS where the live leg was asked for (`askVariable`) —
//  the posture of the copy-freshness legs above.

/// The `copies.json` member that carries the pin.
[<Literal>]
let pinMember = "corpus"

/// The repository the pin must name — the one `cloneUrl` points at, as `owner/name`.
[<Literal>]
let pinRepository = "fuaran-ui/fuaran-ui-specification"

/// The corpus commit this repository certifies against, and the account of its last move.
type CorpusPin =
    {
        /// `owner/name` on GitHub — always `pinRepository`; carried so the workflows read it too.
        Repository: string
        /// The pinned commit, 40 lowercase hex.
        Sha: string
        /// The day of the last bump, `yyyy-MM-dd`.
        Date: string
        /// Why the pin last moved — the change that needed it.
        Reason: string
    }

let private isFullSha (s: string) =
    s.Length = 40
    && s |> Seq.forall (fun c -> (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))

let private isIsoDate (s: string) =
    let mutable parsed = DateTime.MinValue

    DateTime.TryParseExact(
        s,
        "yyyy-MM-dd",
        Globalization.CultureInfo.InvariantCulture,
        Globalization.DateTimeStyles.None,
        &parsed
    )

/// The pin `copies.json`'s text declares, or every reason it does not — collected, so a record with
/// three defects is fixed once. The workflow step (`.github/scripts/corpus-pin.ps1`) applies the same
/// four rules, so a record this accepts is one CI can check out, and one this refuses fails there by
/// name too.
let readPin (copiesText: string) : Result<CorpusPin, string list> =
    match Json.parse copiesText with
    | Error e -> Error [ sprintf "copies.json is not JSON (%s)" e ]
    | Ok(JObj fields) ->
        match fields |> List.tryFind (fun (k, _) -> k = pinMember) with
        | None ->
            Error
                [ sprintf
                      "copies.json declares no `%s` record — the corpus pin (repository, sha, date, reason) every corpus checkout reads"
                      pinMember ]
        | Some(_, JObj record) ->
            let str name =
                match record |> List.tryFind (fun (k, _) -> k = name) with
                | Some(_, JStr s) -> Some s
                | _ -> None

            let field name (valid: string -> bool) (rule: string) =
                match str name with
                | Some s when valid s -> Ok s
                | Some s -> Error(sprintf "`%s.%s` is '%s', which is not %s" pinMember name s rule)
                | None -> Error(sprintf "`%s.%s` is missing or not a string (%s)" pinMember name rule)

            let repository =
                field "repository" (fun s -> s = pinRepository) (sprintf "'%s'" pinRepository)

            let sha = field "sha" isFullSha "a full commit SHA, 40 lowercase hex"
            let date = field "date" isIsoDate "a yyyy-MM-dd date"

            let reason =
                field "reason" (fun s -> not (String.IsNullOrWhiteSpace s)) "a non-blank account of the last bump"

            match repository, sha, date, reason with
            | Ok r, Ok s, Ok d, Ok why ->
                Ok
                    { Repository = r
                      Sha = s
                      Date = d
                      Reason = why }
            | r, s, d, why ->
                Error(
                    [ r; s; d; why ]
                    |> List.choose (function
                        | Error e -> Some e
                        | Ok _ -> None)
                )
        | Some _ -> Error [ sprintf "copies.json's `%s` member is not an object" pinMember ]
    | Ok _ -> Error [ "copies.json is not a JSON object" ]

/// This repository's `copies.json` — through the same root marker the snapshot store uses, so a
/// linked worktree reads its own copy.
let pinFile () : string = Snapshots.repoFile "copies.json"

/// The committed pin.
let pin () : Result<CorpusPin, string list> =
    let path = pinFile ()

    try
        readPin (File.ReadAllText path)
        |> Result.mapError (List.map (fun e -> sprintf "%s (%s)" e path))
    with e ->
        Error [ sprintf "copies.json could not be read at '%s': %s" path e.Message ]

/// Where a corpus checkout stands relative to the pin.
type PinDrift =
    /// HEAD is the pinned commit.
    | AtPin of sha: string
    /// HEAD descends from the pin: the clone carries the pinned corpus and more besides.
    | Ahead of pinned: string * head: string
    /// HEAD is an ancestor of the pin: the clone predates what this repository certifies against.
    | Behind of pinned: string * head: string
    /// Both commits are known and neither contains the other.
    | Diverged of pinned: string * head: string
    /// The clone does not hold the pinned commit at all — behind it, or never fetched it.
    | PinUnknown of pinned: string * head: string
    /// The position could not be read: no git, or the directory is not a checkout of its own.
    | Unreadable of why: string

/// `git <arguments>` in `dir`, as (exit code, trimmed output) — the ancestry questions answer by
/// EXIT CODE (`merge-base --is-ancestor` says "no" with 1 and "cannot say" with 128), which the
/// shared `ChildProcess.git` folds into one error.
let private gitExit (dir: string) (arguments: string) : Result<int * string, string> =
    ChildProcess.command "git" arguments
    |> ChildProcess.inDir dir
    |> ChildProcess.run
    |> Result.map (fun o -> o.Exit, (o.Stdout + o.Stderr).Trim())

let private samePath (a: string) (b: string) =
    let norm (p: string) =
        Path.GetFullPath(p).TrimEnd('/', '\\').Replace('\\', '/')

    String.Equals(norm a, norm b, StringComparison.OrdinalIgnoreCase)

/// Where the checkout at `root` stands relative to `pinned`.
///
/// `root` must be a git checkout OF ITS OWN: a plain copy of the corpus sitting inside another
/// repository (this one's `.gitignore`d `wire-format-fixtures/`, say) would otherwise answer with
/// the ENCLOSING repository's HEAD, a SHA that means nothing here.
let driftAt (pinned: string) (root: string) : PinDrift =
    match git root "rev-parse --show-toplevel" with
    | Error why -> Unreadable(sprintf "'%s' is not a git checkout: %s" root why)
    | Ok top when not (samePath top root) ->
        Unreadable(
            sprintf "'%s' is not a git checkout of its own — git answers for the enclosing repository at '%s'" root top
        )
    | Ok _ ->
        match git root "rev-parse HEAD" with
        | Error why -> Unreadable(sprintf "the corpus HEAD at '%s' could not be read: %s" root why)
        | Ok head when head = pinned -> AtPin head
        | Ok head ->
            match gitExit root (sprintf "cat-file -e %s^{commit}" pinned) with
            | Error why -> Unreadable why
            | Ok(code, _) when code <> 0 -> PinUnknown(pinned, head)
            | Ok _ ->
                let isAncestor a b =
                    match gitExit root (sprintf "merge-base --is-ancestor %s %s" a b) with
                    | Ok(0, _) -> Ok true
                    | Ok(1, _) -> Ok false
                    | Ok(code, out) -> Error(sprintf "`git merge-base --is-ancestor` exited %d: %s" code out)
                    | Error why -> Error why

                match isAncestor pinned head, isAncestor head pinned with
                | Ok true, _ -> Ahead(pinned, head)
                | Ok false, Ok true -> Behind(pinned, head)
                | Ok false, Ok false -> Diverged(pinned, head)
                | Error why, _
                | _, Error why -> Unreadable why

/// What a drift reading costs a run.
type PinGrade =
    /// The checkout is the pinned commit.
    | PinHolds
    /// Reported, and the run continues.
    | PinWarn of report: string
    /// Fails the run.
    | PinFail of report: string

/// The grade of `drift`, where `fatal` is the ask (`askVariable` set). Ahead is never fatal: it is
/// what a clone looks like while a corpus change is in flight, and the change that needs it bumps
/// the pin. Everything that is NOT the pinned corpus or a descendant of it fails where the live leg
/// was asked for, and is reported where it was not.
let grade (fatal: bool) (copiesPath: string) (drift: PinDrift) : PinGrade =
    let lines (verdict: string) (pinned: string) (head: string) (remedy: string) =
        String.concat
            "\n"
            [ sprintf "the corpus checkout is %s the pin." verdict
              sprintf "  pinned (%s `%s.sha`)  %s" copiesPath pinMember pinned
              sprintf "  checked out (HEAD)  %s" head
              "  " + remedy ]

    let behind report =
        if fatal then
            PinFail report
        else
            PinWarn(
                report
                + sprintf
                    "\n  Reported, not failed: %s is unset. CI checks the pin itself out, so it cannot stand here."
                    askVariable
            )

    match drift with
    | AtPin _ -> PinHolds
    | Ahead(pinned, head) ->
        PinWarn(
            lines
                "AHEAD of"
                pinned
                head
                "Normal while a corpus change is in flight. The Core change that needs it bumps the pin in the same commit (docs/conformance-corpus.md, \"Bumping the pin\"); until then CI certifies against the pin, not this clone."
        )
    | Behind(pinned, head) ->
        behind (
            lines
                "BEHIND"
                pinned
                head
                "Fetch the corpus (`git -C <corpus> pull --ff-only`) or check the pin out: this run certifies against an older corpus than CI does."
        )
    | Diverged(pinned, head) ->
        behind (
            lines
                "DIVERGED from"
                pinned
                head
                "The clone neither contains the pin nor is contained by it. Check the pin out to certify what CI certifies."
        )
    | PinUnknown(pinned, head) ->
        behind (
            lines
                "NOT CARRYING"
                pinned
                head
                "The clone does not hold the pinned commit: fetch it (`git -C <corpus> fetch origin`) and read again."
        )
    | Unreadable why ->
        behind (
            sprintf
                "the corpus checkout's position against the pin (%s `%s.sha`) could not be read: %s"
                copiesPath
                pinMember
                why
        )

/// One line on where `root` stands against the committed pin — appended to the copy-freshness legs'
/// reports, so a finding says which side moved before anyone reads its detail.
let pinSummary (root: string) : string =
    match pin () with
    | Error errs -> "corpus pin: unreadable — " + String.concat "; " errs
    | Ok p ->
        match driftAt p.Sha root with
        | AtPin sha -> sprintf "corpus pin: the checkout is AT the pin (%s)" sha
        | Ahead(pinned, head) -> sprintf "corpus pin: the checkout (%s) is AHEAD of the pin (%s)" head pinned
        | Behind(pinned, head) -> sprintf "corpus pin: the checkout (%s) is BEHIND the pin (%s)" head pinned
        | Diverged(pinned, head) -> sprintf "corpus pin: the checkout (%s) has DIVERGED from the pin (%s)" head pinned
        | PinUnknown(pinned, head) ->
            sprintf "corpus pin: the checkout (%s) does not carry the pinned commit (%s)" head pinned
        | Unreadable why -> "corpus pin: position unreadable — " + why
