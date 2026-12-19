module Fuaran.Core.Tests.CertificationVectors

// The certification vocabularies' drawn and adversarial vectors (Phases 292, 303): the draw the
// three-way differential (`IdlThreeHostTests`), the schema leg and the F* facts module share. Seeded per
// vocabulary, so a divergence reproduces from the seed and index alone. The F* facts module
// (`proofs/VocabularyVectors.fst`) is written from here by the tool's `render fstar`.

open System
open System.IO
open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types

let adversarialFloats =
    [ nan
      infinity
      -infinity
      -0.0
      2.0
      -2.0
      1e15
      1e21
      1e300
      5e-324
      0.1
      123456789012345680.0
      Double.MaxValue ]

let adversarialKeys =
    [ ""
      "$type"
      "kind"
      "id"
      "a\"b"
      "\\"
      "\u0000"
      "é"
      "😀"
      "Z"
      "a"
      "_"
      "10"
      "9"
      "0" ]

/// A type-guided rewrite, bottom-up: every child is rewritten first, then `f` may replace the
/// value at its slot (`None` keeps it). One walk for the adversarial pass and the hosted draw,
/// so both see every slot the presence rules leave on the wire and no other.
let rec rewrite (idl: Idl) (f: IdlType -> IdlValue -> IdlValue option) (t: IdlType) (v: IdlValue) : IdlValue =
    let recur = rewrite idl f

    let fields subst (decl: IdlField list) (fs: (string * IdlValue) list) =
        fs
        |> List.map (fun (n, fv) ->
            match decl |> List.tryFind (fun fd -> fd.Name = n) with
            | Some fd when fd.Opt <> HostOnly -> n, recur (TypeParams.substitute subst fd.Type) fv
            | _ -> n, fv)

    let inner =
        match t, v with
        | TList it, VList xs -> VList(xs |> List.map (recur it))
        | TMap vt, VMap entries -> VMap(entries |> List.map (fun (k, ev) -> k, recur vt ev))
        | TRecord(n, _), VRecord fs ->
            match idl.Records |> List.tryFind (fun r -> r.Name = n) with
            | Some r -> VRecord(fields Map.empty r.Fields fs)
            | None -> v
        | TUnion(n, args), VUnion(tag, fs) ->
            match idl.Unions |> List.tryFind (fun u -> u.Name = n) with
            | Some u ->
                match TypeParams.bind u args, u.Cases |> List.tryFind (fun c -> c.Tag = tag) with
                | Some subst, Some c -> VUnion(tag, fields subst c.Fields fs)
                | _ -> v
            | None -> v
        | TNode, VNode(id, tag, fs) ->
            match idl.Kinds |> List.tryFind (fun k -> k.Tag = tag) with
            | Some k -> VNode(id, tag, fields Map.empty k.Fields fs)
            | None -> v
        | TNode, VNodeEnv(id, env, tag, fs) ->
            match idl.Kinds |> List.tryFind (fun k -> k.Tag = tag) with
            | Some k -> VNodeEnv(id, fields Map.empty idl.NodeFields env, tag, fields Map.empty k.Fields fs)
            | None -> v
        | _ -> v

    f t inner |> Option.defaultValue inner

let adversarial (idl: Idl) (rng: Random) : IdlValue -> IdlValue =
    rewrite
        idl
        (fun t v ->
            match t, v with
            | TFloat, (VFloat _ | VInt _) when rng.Next 3 = 0 ->
                Some(VFloat adversarialFloats[rng.Next adversarialFloats.Length])
            | TMap _, VMap entries ->
                let keys =
                    adversarialKeys
                    |> List.sortBy (fun _ -> rng.Next())
                    |> List.truncate (List.length entries)

                Some(VMap(List.zip keys (List.map snd entries)))
            | _ -> None)
        TNode

/// The vectors for one vocabulary: `count` sampled nodes, each followed by its adversarial
/// variant (seeded, so a divergence reproduces from the seed and index alone).
///
/// `hosted` names, per hosted slot's encoder, the draw that stands in for the sampler's: a hosted
/// slot that declares no wire form is drawn as arbitrary JSON, which the interpreter and the
/// TypeScript host carry verbatim and a compiled host's own codec need not admit. The compiled
/// host is the one whose value space is the host type, so its slot is drawn from it.
let vectorsFor (idl: Idl) (hosted: Map<string, Random -> JVal>) (seed: int) (count: int) : IdlValue list =
    let rng = Random seed
    let tags = idl.Kinds |> List.map _.Tag

    let rehost =
        rewrite idl (fun t v ->
            match t, v with
            | THosted h, VJson _ -> hosted.TryFind h.Encode |> Option.map (fun draw -> VJson(draw rng))
            | _ -> None)

    (match Sample.trySampleNodes idl tags seed count with
     | Ok vs -> vs
     | Error r -> failwithf "the sampler refused: %s" r.Describe)
    |> List.map (rehost TNode)
    |> List.collect (fun v -> [ v; adversarial idl rng v ])


/// The reference vocabulary's hosted `series` slot, drawn from the host type its prelude
/// codec reads (`float list`): finite floats only, since a non-finite float inside a verbatim
/// hosted value has no canonical rendering of its own and the interpreter refuses it (Revision 292).
let seriesDraw (rng: Random) : JVal =
    let pool = [ 0.0; 1.0; -2.5; 2.0; 1e21; 5e-324; 0.1; -0.0 ]
    JArr [ for _ in 1 .. rng.Next 4 -> JFloat pool[rng.Next pool.Length] ]

/// A certification vocabulary as the vectors are drawn over it: its name (which seeds its draw), the
/// vocabulary, and the draw standing in for the sampler at each hosted slot a compiled host reads.
type Vocabulary =
    { Name: string
      Idl: Idl
      HostedDraw: Map<string, Random -> JVal> }

/// The certification set, in the order every leg meets it.
let vocabularies: Vocabulary list =
    [ { Name = "document"
        Idl = SecondDomainIdl.docIdl
        HostedDraw = Map.empty }
      { Name = "score"
        Idl = ScoreDomainIdl.scoreIdl
        HostedDraw = Map.empty }
      { Name = "reference"
        Idl = ReferenceIdl.refIdl
        HostedDraw = Map.ofList [ "encSeries", seriesDraw ] } ]

/// Vectors per vocabulary before the adversarial pass doubles them. Seeded per vocabulary.
let perVocabulary = 600

let seedOf (name: string) = 20261002 + name.Length

/// An op holder: the vocabulary plus one kind whose only field is an op, so the sampler —
/// which draws nodes — draws ops through it. Nothing is added to the vocabulary's op set;
/// the holder vocabulary is returned beside the ops, since a drawn bare kind may be it.
let opsOf (idl: Idl) (seed: int) (count: int) : Idl * IdlValue list =
    let holder =
        { idl with
            Kinds =
                idl.Kinds
                @ [ { Tag = "OpHolder303"
                      Category = "probe"
                      Fields =
                        [ { Name = "op"
                            Type = TOp
                            Opt = Required
                            Aliases = []
                            Keyed = false
                            Presence = None
                            Annotations = Annotations.Empty } ]
                      Annotations = Annotations.Empty } ] }

    holder,
    (match Sample.trySampleNodes holder [ "OpHolder303" ] seed count with
     | Ok vs -> vs
     | Error r -> failwithf "the sampler refused: %s" r.Describe)
    |> List.choose (function
        | VNode(_, _, [ "op", op ])
        | VNodeEnv(_, _, _, [ "op", op ]) -> Some op
        | _ -> None)

// ---------------------------------------------------------------------------
// The differential's vectors, for the schema leg (IdlSchemaValidatorTests): the schema is
// certified over exactly the documents the three hosts are.
// ---------------------------------------------------------------------------

/// Every certification vocabulary with its drawn and adversarial wires.
let certificationWires () : (string * Idl * string list) list =
    vocabularies
    |> List.map (fun c ->
        c.Name,
        c.Idl,
        vectorsFor c.Idl c.HostedDraw (seedOf c.Name) perVocabulary
        |> List.choose (fun v -> Encode.encode c.Idl v |> Result.toOption))

/// The reference vocabulary's drawn ops (the wire's second root), with the holder vocabulary
/// they encode under.
let certificationOps () : Idl * string list =
    let idl, ops = opsOf ReferenceIdl.refIdl 303 200
    idl, ops |> List.choose (fun op -> Encode.encodeOp idl op |> Result.toOption)

// ---------------------------------------------------------------------------
// The F* leg of the differential: the interpreter's vectors as NORMALISER facts over each
// certification vocabulary's generated model (`proofs/VocabularyVectors.fst`). The F* target
// refuses a vector its model cannot express, naming it; the selection here keeps the first
// `vectorsPerModel` the target admits, in the differential's own seeded order, so the drawn and
// the adversarial vectors both reach it.
// ---------------------------------------------------------------------------

let vectorsPerModel = 12

/// The committed module's name and path.
let vectorsModuleName = "VocabularyVectors"

/// Whether a wire carries one of the adversarial pass's map keys that no vocabulary member is
/// spelled as — the vectors that put a model's map members under the hostile keys. Sorted first
/// (stably), so the facts carry them rather than whichever draws happen to come first.
let hostileKey (wire: string) =
    [ ""; "a\"b"; "\\"; "\u0000"; "10"; "9"; "0" ]
    |> List.exists (fun k -> wire.Contains(Canonical.write Rendering.CrossHost (JStr k) + ":"))

let vectorModels () : VectorModel list =
    let wires = certificationWires ()

    [ "DocVocabulary", "D", "document"
      "ScoreVocabulary", "S", "score"
      "Vocabulary", "R", "reference" ]
    |> List.map (fun (model, prefix, name) ->
        let _, idl, ws = wires |> List.find (fun (n, _, _) -> n = name)

        let one (w: string) : VectorModel =
            { Model = model
              Prefix = prefix
              Idl = (checkedOf idl)
              Wires = [ w ] }

        { one "" with
            Wires =
                ws
                |> List.distinct
                |> List.sortBy (fun w -> if hostileKey w then 0 else 1)
                |> List.filter (fun w -> FStarTarget.vectorsModule "Probe" [ one w ] |> Result.isOk)
                |> List.truncate vectorsPerModel })

// ---------------------------------------------------------------------------
// Revision 722 — the DECODE vectors. The facts above have the normaliser evaluate each model's ENCODER.
// A presence-keyed union's reading is a function of the DECODER (which case the keys present pick,
// and that two cases left is refused), and the generated round trip speaks only of documents the
// encoder writes, so nothing above evaluates it on a document. These do: the inline-declaration
// models' `dec_node` on documents the interpreter wrote, and on documents the interpreter refuses.
// ---------------------------------------------------------------------------

/// A document as the interpreter writes it: read, then written.
let private interpreterWrote (idl: Idl) (doc: string) : string =
    match Decode.decode idl doc |> Result.bind (Encode.encode idl) with
    | Ok s -> s
    | Error m -> failwithf "the interpreter did not rewrite %s: %s" doc m

/// What a holders document exercises: its kind, and each case of a presence-keyed union whose key
/// it carries. `P` is `p` with neither case that synthesises it; `B` is `x` without `kc`, which
/// synthesises it.
let holdersCoverage (doc: string) : string list =
    let has (key: string) =
        doc.Contains(Canonical.write Rendering.CrossHost (JStr key) + ":")

    let tag =
        [ "G"; "H"; "I" ]
        |> List.tryFind (fun t -> doc.Contains("\"$type\":\"" + t + "\""))
        |> Option.defaultValue "?"

    [ if has "ka" then
          "A"
      if has "x" && not (has "kc") then
          "B"
      if has "kc" then
          "C"
      if has "p" && not (has "q") && not (has "r") then
          "P"
      if has "q" then
          "Q"
      if has "r" then
          "R"
      if has "sk" then
          "S" ]
    |> List.map (fun c -> tag + "/" + c)

/// Every (kind, case) pair the holders decode vectors reach: the three cases of `K` and the four of
/// `K3` under `G` (a kind's own fields) and `H` (a plain record and a tagged case), and the four of
/// `K3` under `I` (a type-parameterised union's case).
let holdersCovered: string list =
    [ for tag, cases in
          [ "G", [ "A"; "B"; "C"; "P"; "Q"; "R"; "S" ]
            "H", [ "A"; "B"; "C"; "P"; "Q"; "R"; "S" ]
            "I", [ "P"; "Q"; "R"; "S" ] ] do
          for c in cases -> tag + "/" + c ]

/// The holders documents the decode facts read: drawn by the sampler, written by the interpreter,
/// each kept for a (kind, case) pair no earlier one reaches, in the draw's seeded order.
let holdersDecodeWires () : string list =
    let one (w: string) : DecodeVectors =
        { Read =
            { Model = "LayoutHoldersVocabulary"
              Prefix = "H"
              Idl = (checkedOf LayoutIdl.holders)
              Wires = [ w ] }
          Refused = [] }

    vectorsFor LayoutIdl.holders Map.empty (seedOf "holders") 400
    |> List.choose (fun v -> Encode.encode LayoutIdl.holders v |> Result.toOption)
    |> List.distinct
    |> List.filter (fun w -> not (hostileKey w))
    |> List.fold
        (fun (kept: string list, covered: Set<string>) w ->
            let adds = holdersCoverage w |> List.filter (fun c -> not (covered.Contains c))

            if
                List.isEmpty adds
                || FStarTarget.vectorsModuleWith "Probe" [] [ one w ] |> Result.isError
            then
                kept, covered
            else
                kept @ [ w ], Set.union covered (Set.ofList adds))
        ([], Set.empty)
    |> fst

/// The decode vectors of the certification set: the layout vocabulary's corpus and the documents
/// it refuses, the holders vocabulary's drawn documents and the documents it refuses, and (Phase
/// 732) the parameterised-record vocabulary's documents and the documents it refuses, in both of its
/// wire configurations.
let decodeVectors () : DecodeVectors list =
    [ { Read =
          { Model = "LayoutVocabulary"
            Prefix = "L"
            Idl = (checkedOf LayoutIdl.layout)
            Wires = LayoutIdl.corpus |> List.map (interpreterWrote LayoutIdl.layout) }
        Refused = LayoutIdl.refused }
      { Read =
          { Model = "LayoutHoldersVocabulary"
            Prefix = "H"
            Idl = (checkedOf LayoutIdl.holders)
            Wires = holdersDecodeWires () }
        Refused = LayoutIdl.holdersRefused }
      { Read =
          { Model = "ParameterisedVocabulary"
            Prefix = "P"
            Idl = (checkedOf ParameterisedRecordsIdl.derived)
            Wires =
              ParameterisedRecordsIdl.modelDocuments
              |> List.map (interpreterWrote ParameterisedRecordsIdl.derived) }
        Refused = ParameterisedRecordsIdl.refused |> List.map snd }
      { Read =
          { Model = "ParameterisedFlatVocabulary"
            Prefix = "PF"
            Idl = (checkedOf ParameterisedRecordsIdl.derivedFlat)
            Wires = ParameterisedRecordsIdl.flatModelDocuments () }
        Refused = ParameterisedRecordsIdl.flatRefused |> List.map snd }
      // Revision 723 — the canonical-form law set's documents, as the law file carries them (aliased,
      // non-canonical, a member under a failed condition), and the documents it refuses; and the
      // documents over the vocabulary declaring every shape.
      { Read =
          { Model = "CanonicalFormVocabulary"
            Prefix = "C"
            Idl = (checkedOf CanonicalFormVectorExport.idl)
            Wires =
              CanonicalFormVectorExport.inputs
              |> List.map (fun (_, _, body) -> CanonicalFormVectorExport.document body) }
        Refused =
          CanonicalFormVectorExport.refusalInputs
          |> List.map (fun (_, _, body) -> CanonicalFormVectorExport.document body) }
      { Read =
          { Model = "CanonicalFormHostsVocabulary"
            Prefix = "CH"
            Idl = (checkedOf CanonicalFormHostsIdl.proved)
            Wires = CanonicalFormHostsIdl.provedDocuments }
        Refused = CanonicalFormHostsIdl.provedRefused |> List.map snd } ]

/// Revision 723 — the canonical-form models' ENCODE facts: for each document the decode facts read, the
/// model's encoder on what the interpreter decodes it to is the canonical bytes the interpreter writes.
let canonicalFormModels () : VectorModel list =
    [ for model, prefix, idl, documents in
          [ "CanonicalFormVocabulary",
            "C",
            CanonicalFormVectorExport.idl,
            CanonicalFormVectorExport.inputs
            |> List.map (fun (_, _, body) -> CanonicalFormVectorExport.document body)
            "CanonicalFormHostsVocabulary", "CH", CanonicalFormHostsIdl.proved, CanonicalFormHostsIdl.provedDocuments ] ->
          { Model = model
            Prefix = prefix
            Idl = (checkedOf idl)
            Wires = documents |> List.map (interpreterWrote idl) |> List.distinct } ]

/// The facts module the generator writes for the certification set.
let vectorsText () : Result<string, CodegenError> =
    FStarTarget.vectorsModuleWith vectorsModuleName (vectorModels () @ canonicalFormModels ()) (decodeVectors ())

let vectorsFile () =
    Snapshots.repoFile ("proofs/" + vectorsModuleName + ".fst")

/// `render fstar`'s share: rewrite `proofs/VocabularyVectors.fst`.
let emitVectors () : int =
    match vectorsText () with
    | Error e ->
        eprintfn "render fstar: %s" (CodegenError.describe e)
        2
    | Ok text ->
        File.WriteAllText(vectorsFile (), text.Replace("\r\n", "\n"), Text.UTF8Encoding false)
        printfn "regenerated %s" (vectorsFile ())
        0

// ---------------------------------------------------------------------------
// The identity rule's vectors (Revision 578, `docs/identity-rule.md`): declared values, as a JSON text in
// the order an author happened to write them, mapped to their address under a named profile over the
// reference vocabulary (`IdentityIdl`). Committed as `conformance/identity/identity.json`.
// ---------------------------------------------------------------------------

/// One identity vector: its name, the profile it mints under, and the record as a host receives it.
type IdentityVector =
    { Name: string
      Profile: EncodingProfile
      Input: string }

/// The method digest every vector shares.
let private identityMethod =
    "sha256:" + Hash.sha256Hex "ordinary least squares, revision 3"

/// The record's members as an author wrote them, in the order given.
let private identityText (members: (string * JVal) list) =
    Canonical.write Rendering.V2 (JObj members)

let private sources (xs: string list) = JArr(xs |> List.map JStr)

let private plainSources = [ "ledger/2026-q3#a1"; "survey/2026-09#b2" ]

let private tagged (members: (string * JVal) list) =
    ("$type", JStr IdentityIdl.RecordTag) :: members

/// The base record in declaration order, under `profile`.
let private baseOf (name: string) (profile: EncodingProfile) (srcs: string list) : IdentityVector =
    { Name = name
      Profile = profile
      Input =
        identityText (
            tagged
                [ "method", JStr identityMethod
                  "sources", sources srcs
                  "value", JStr "12.34" ]
        ) }

/// The vectors, in table order. Each pair the rule speaks of is `identityRelations`.
let identityVectors: IdentityVector list =
    let v2 = EncodingProfile.V2
    let lineFeed = [ "ledger/2026-q3\na1"; "survey/2026-09#b2" ]

    [ baseOf "declared order" v2 plainSources
      { Name = "members permuted"
        Profile = v2
        Input =
          identityText (
              [ "value", JStr "12.34"
                "sources", sources plainSources
                "$type", JStr IdentityIdl.RecordTag
                "method", JStr identityMethod ]
          ) }
      { Name = "unit at its default, written"
        Profile = v2
        Input =
          identityText (
              tagged
                  [ "method", JStr identityMethod
                    "sources", sources plainSources
                    "value", JStr "12.34"
                    "unit", JStr IdentityIdl.DefaultUnit ]
          ) }
      { Name = "unit present, not its default"
        Profile = v2
        Input =
          identityText (
              tagged
                  [ "method", JStr identityMethod
                    "sources", sources plainSources
                    "value", JStr "12.34"
                    "unit", JStr "kg" ]
          ) }
      { Name = "value one digit apart"
        Profile = v2
        Input =
          identityText (
              tagged
                  [ "method", JStr identityMethod
                    "sources", sources plainSources
                    "value", JStr "12.35" ]
          ) }
      baseOf "sources in another order" v2 (List.rev plainSources)
      baseOf "declared order, profile v1" EncodingProfile.V1 plainSources
      baseOf "a source carrying a line feed, profile v1" EncodingProfile.V1 lineFeed
      baseOf "a source carrying a line feed, profile v2" v2 lineFeed ]

/// The pairs the rule makes a claim about: two vector names and whether their addresses are equal.
let identityRelations: (string * string * bool) list =
    [ "declared order", "members permuted", true
      "declared order", "unit at its default, written", true
      "declared order", "unit present, not its default", false
      "declared order", "value one digit apart", false
      "declared order", "sources in another order", false
      "declared order", "declared order, profile v1", true
      "a source carrying a line feed, profile v1", "a source carrying a line feed, profile v2", false ]

/// One vector's canonical text under its profile and its address, the rule applied: read through the
/// vocabulary, take the canonical form, render it under the profile, hash it.
let identityAnswer (v: IdentityVector) : Result<string * string, string> =
    IdentityIdl.read v.Input
    |> Result.bind IdentityIdl.canonicalValue
    |> Result.bind (fun canonical ->
        IdentityIdl.address v.Profile canonical
        |> Result.map (fun address -> Canonical.write (Rendering.ofProfile v.Profile) canonical, address))

/// The table's lines: name, profile, input, canonical text, address, separated by one TAB.
let identityLines () : string list =
    [ for v in identityVectors do
          match identityAnswer v with
          | Ok(canonical, address) ->
              yield String.Join("\t", [ v.Name; EncodingProfile.name v.Profile; v.Input; canonical; address ])
          | Error e -> failwithf "identity vector '%s': %s" v.Name e ]
