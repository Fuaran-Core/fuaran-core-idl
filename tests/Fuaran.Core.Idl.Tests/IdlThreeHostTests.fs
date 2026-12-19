module Fuaran.Core.Tests.IdlThreeHostTests

// ---------------------------------------------------------------------------
// Revision 303 — the IDL emitter compiles what it emits, and the three hosts agree.
//
// Before this phase the suite proved the three hosts of a vocabulary — the reference
// interpreter (`Encode` / `Decode`), the generated F# module and the generated TypeScript
// module — agree on the shapes the sampler happens to draw, by BYTES, and compiled the
// generated F# of one certification vocabulary out of three. Both halves had a hole the
// second review pass walked through:
//
//   * the score vocabulary's generated F# did not compile (a field-less kind was emitted as
//     `{ }`), and nothing noticed, because the suite only regenerated it;
//   * byte identity is not value identity — a transparent case over an object-capable type
//     re-encodes to the same bytes as a DIFFERENT value on every host, and the interpreter
//     refused the WIRE_FORMAT §7 sentinels its own encoder writes, which no byte comparison
//     over finite floats could see.
//
// So this file holds: the drift guards for the two newly compiled fixtures; a standing
// THREE-WAY differential over every certification vocabulary, with an adversarial pass over
// the sampler's draws, asserting VALUE equality beside byte identity on every host; the
// declaration refusals that keep the transparent-case class out; the §7 decode direction;
// and the harden-policy entry check.
//
// VALUE equality is stated in one normal form (`valueKey` below): a value's fields in
// declared order with the presence rules applied (an absent optional is absent, an absent
// omit-at-default member is its default, a host-only member is not data), floats under the
// canonical float layout (so `-0.0` is `0`, and `NaN` is `NaN`), a JSON or hosted slot by its
// canonical rendering, and a MAP as its key set — a map's entry order is not part of its value
// (the "P1" map-order mismatch: the interpreter keeps a decoded map in wire order, the F#
// host in `Map` order, the TypeScript host in object order; the normal form is where that is
// settled, and DECISIONS records it). What the normal form keeps is the CASE of every union
// and the kind of every node, which is exactly what bytes lose.
// ---------------------------------------------------------------------------

open System
open System.IO
open Expecto
open Microsoft.FSharp.Reflection
open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types
open Fuaran.Core.Tests.CertificationVectors

// ---------------------------------------------------------------------------
// The value normal form.
// ---------------------------------------------------------------------------

let private floatKey (f: float) =
    Canonical.write Rendering.CrossHost (JFloat f)

let private fieldValue (name: string) (fields: (string * IdlValue) list) =
    fields
    |> List.tryPick (fun (n, v) ->
        match v with
        | VAbsent -> None
        | _ when n = name -> Some v
        | _ -> None)

/// One string per value: two values of a type are the same value exactly when their keys are
/// equal. See the header for what the form keeps and what it settles.
let rec valueKey (idl: Idl) (t: IdlType) (v: IdlValue) : string =
    match t, v with
    | TStr, VStr s -> "s" + Canonical.write Rendering.CrossHost (JStr s)
    | TInt, VInt i -> "i" + string i
    | TBool, VBool b -> if b then "true" else "false"
    | TFloat, VFloat f -> "f" + floatKey f
    | TFloat, VInt i -> "f" + floatKey (float i)
    | TEnum _, VEnum c -> "e" + Canonical.write Rendering.CrossHost (JStr c)
    | (TClosure | TFn _), _ -> "closure"
    | TOpaque, _ -> "opaque"
    | (TJson | THosted _), VJson j -> "j" + Canonical.write Rendering.CrossHost j
    | TList inner, VList xs -> "[" + (xs |> List.map (valueKey idl inner) |> String.concat ",") + "]"
    | TMap vt, VMap entries ->
        "{"
        + (entries
           |> List.sortWith (fun (a, _) (b, _) -> String.CompareOrdinal(a, b))
           |> List.map (fun (k, ev) -> Canonical.write Rendering.CrossHost (JStr k) + ":" + valueKey idl vt ev)
           |> String.concat ",")
        + "}"
    | TRecord(n, args), VRecord fs ->
        match idl.Records |> List.tryFind (fun r -> r.Name = n) with
        | Some r ->
            // Revision 732 — a record's members are keyed at the reference's instantiation, as a
            // union case's are.
            match TypeParams.bindRecord r args with
            | Some subst -> "R" + n + "(" + fieldsKey idl subst r.Fields fs + ")"
            | None -> sprintf "?record %s applied to %d" n (List.length args)
        | None -> sprintf "?record %s" n
    | TUnion(n, args), VUnion(tag, fs) ->
        match idl.Unions |> List.tryFind (fun u -> u.Name = n) with
        | Some u ->
            match TypeParams.bind u args, u.Cases |> List.tryFind (fun c -> c.Tag = tag) with
            | Some subst, Some c -> "U" + n + "." + tag + "(" + fieldsKey idl subst c.Fields fs + ")"
            | _ -> sprintf "?case %s.%s" n tag
        | None -> sprintf "?union %s" n
    | (TKind | TOp), VUnion(tag, fs) ->
        let owners = if t = TKind then idl.Kinds else idl.Ops

        match owners |> List.tryFind (fun k -> k.Tag = tag) with
        | Some k -> "K" + tag + "(" + fieldsKey idl Map.empty k.Fields fs + ")"
        | None -> sprintf "?tag %s" tag
    | TNode, VNode(id, tag, fs) -> nodeKey idl id [] tag fs
    | TNode, VNodeEnv(id, env, tag, fs) -> nodeKey idl id env tag fs
    // Revision 639 — a string-borne scalar is its canonical text; a set and a keyed map are their
    // element (entry) keys SORTED, since a host's set or map holds no order of its own.
    | (TInt64 | TDecimal | TBytes | TTimeOfDay | TDuration), VStr s -> "x" + s
    | TTuple cs, VList xs when List.length cs = List.length xs ->
        "(" + (List.map2 (valueKey idl) cs xs |> String.concat ",") + ")"
    | TSet e, VList xs -> "S{" + (xs |> List.map (valueKey idl e) |> List.sort |> String.concat ",") + "}"
    | TKeyedMap(k, vt), VList pairs ->
        "M{"
        + (pairs
           |> List.map (function
               | VList [ kv; vv ] -> valueKey idl k kv + ":" + valueKey idl vt vv
               | other -> sprintf "?entry %A" other)
           |> List.sort
           |> String.concat ",")
        + "}"
    | _ -> sprintf "?%A=%A" t v

and private fieldsKey
    (idl: Idl)
    (subst: Map<string, IdlType>)
    (decl: IdlField list)
    (fs: (string * IdlValue) list)
    : string =
    decl
    |> List.choose (fun f ->
        let ty = TypeParams.substitute subst f.Type

        match f.Opt, fieldValue f.Name fs with
        | HostOnly, _ -> None
        | Optional, None -> None
        | OmitDefault d, None -> Some(f.Name + "=" + valueKey idl ty d)
        | Required, None -> Some(f.Name + "=<missing>")
        | _, Some v -> Some(f.Name + "=" + valueKey idl ty v))
    |> String.concat ";"

and private nodeKey (idl: Idl) (id: string) env (tag: string) fs : string =
    match idl.Kinds |> List.tryFind (fun k -> k.Tag = tag) with
    | Some k ->
        "N"
        + Canonical.write Rendering.CrossHost (JStr id)
        + ":"
        + tag
        + "("
        + fieldsKey idl Map.empty k.Fields fs
        + ")env("
        + fieldsKey idl Map.empty idl.NodeFields env
        + ")"
    | None -> sprintf "?kind %s" tag

// ---------------------------------------------------------------------------
// The compiled host's value, read back into the interpreter's value model by reflection,
// guided by the vocabulary — the generated types are the vocabulary's shape, so the walk is
// the inverse of the type emitter: a record field is the field's name with its first letter
// upper-cased, an optional field is an `option`, a field-less declaration is a marker union.
// ---------------------------------------------------------------------------

let private pascal (s: string) =
    if s.Length = 0 then
        s
    else
        string (Char.ToUpperInvariant s[0]) + s.Substring 1

let private prop (o: obj) (name: string) : obj =
    match o.GetType().GetProperty name with
    | null -> failwithf "the compiled value of type %s has no member %s" (o.GetType().Name) name
    | p -> p.GetValue o

let private someOf (o: obj) : obj option =
    // `None` is null at runtime; `Some x` is a union value with one field.
    if isNull o then
        None
    else
        let _, fields = FSharpValue.GetUnionFields(o, o.GetType())
        Some fields[0]

let rec private toIdl (hosted: Map<string, obj -> JVal>) (idl: Idl) (t: IdlType) (o: obj) : IdlValue =
    let recur = toIdl hosted idl

    match t with
    | TStr -> VStr(unbox<string> o)
    | TInt -> VInt(unbox<int> o)
    | TBool -> VBool(unbox<bool> o)
    | TFloat -> VFloat(unbox<float> o)
    | TClosure
    | TFn _ -> VClosure
    | TOpaque -> VOpaque
    | TJson -> VJson(unbox<JVal> o)
    | THosted h ->
        match hosted.TryFind h.Encode with
        | Some enc -> VJson(enc o)
        | None -> failwithf "no host codec registered for %s" h.Encode
    | TEnum n ->
        let e = idl.Enums |> List.find (fun e -> e.Name = n)
        let case, _ = FSharpValue.GetUnionFields(o, o.GetType())
        VEnum(e.WireOf case.Name)
    | TList inner -> VList [ for x in (o :?> Collections.IEnumerable) -> recur inner x ]
    | TMap vt ->
        VMap [ for kv in (o :?> Collections.IEnumerable) -> unbox<string> (prop kv "Key"), recur vt (prop kv "Value") ]
    | TRecord(n, args) ->
        let r = idl.Records |> List.find (fun r -> r.Name = n)
        // Revision 732 — the reference's binding, as the union arm below has.
        let subst = TypeParams.bindRecord r args |> Option.defaultValue Map.empty

        if List.isEmpty r.Fields then
            VRecord []
        else
            VRecord(fieldsOf hosted idl subst r.Fields (fun f -> prop o (pascal f.Name)))
    | TUnion(n, args) ->
        let u = idl.Unions |> List.find (fun u -> u.Name = n)
        let subst = TypeParams.bind u args |> Option.defaultValue Map.empty
        let case, values = FSharpValue.GetUnionFields(o, o.GetType())
        let c = u.Cases |> List.find (fun c -> c.Tag = case.Name)

        let byName =
            List.zip (c.Fields |> List.map _.Name) (List.ofArray values) |> Map.ofList

        VUnion(case.Name, fieldsOf hosted idl subst c.Fields (fun f -> byName[f.Name]))
    | TNode ->
        let kindVal = prop o "Kind"
        let case, specs = FSharpValue.GetUnionFields(kindVal, kindVal.GetType())
        let k = idl.Kinds |> List.find (fun k -> k.Tag = case.Name)

        let fields =
            if List.isEmpty k.Fields then
                []
            else
                fieldsOf hosted idl Map.empty k.Fields (fun f -> prop specs[0] (pascal f.Name))

        let env =
            fieldsOf hosted idl Map.empty idl.NodeFields (fun f -> prop o (pascal f.Name))

        let id = unbox<string> (prop o "Id")

        match env with
        | [] -> VNode(id, k.Tag, fields)
        | _ -> VNodeEnv(id, env, k.Tag, fields)
    // Revision 639 — the F# host's shapes of the wider data universe.
    | TInt64 -> VStr(string (unbox<int64> o))
    | TDecimal
    | TTimeOfDay
    | TDuration -> VStr(unbox<string> o)
    | TBytes -> VStr(Convert.ToBase64String(unbox<byte[]> o))
    | TTuple cs -> VList(List.map2 recur cs (FSharpValue.GetTupleFields o |> List.ofArray))
    | TSet e -> VList [ for x in (o :?> Collections.IEnumerable) -> recur e x ]
    | TKeyedMap(k, vt) ->
        VList
            [ for kv in (o :?> Collections.IEnumerable) -> VList [ recur k (prop kv "Key"); recur vt (prop kv "Value") ] ]
    | TKind
    | TOp
    | TVar _ -> failwithf "no compiled value of %A" t

and private fieldsOf hosted idl subst (decl: IdlField list) (read: IdlField -> obj) =
    decl
    |> List.choose (fun f ->
        let ty = TypeParams.substitute subst f.Type

        match f.Opt with
        | HostOnly -> None
        | Optional -> someOf (read f) |> Option.map (fun x -> f.Name, toIdl hosted idl ty x)
        | Required
        | OmitDefault _ -> Some(f.Name, toIdl hosted idl ty (read f)))

// ---------------------------------------------------------------------------
// The adversarial pass: the sampler's draws with the shapes it does not reach planted in —
// non-finite and whole-valued floats at float slots (the §7 sentinels, and the layouts where
// a host's shortest round trip and the canonical one part), and map keys that collide with
// the envelope's and the discriminator's names, need escaping, sort differently under
// Ordinal and under JavaScript's integer-key rule, or are empty.
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// The three hosts.
// ---------------------------------------------------------------------------

/// A compiled generated module, behind the two entry points every one of them exports.
type private Compiled =
    { Decode: string -> Result<obj, DecodeError>
      Encode: obj -> string
      Hosted: Map<string, obj -> JVal> }

/// A certification vocabulary as the differential runs it: the vocabulary the interpreter and
/// the TypeScript host are generated from, and the compiled F# module beside it.
type private Certified =
    { Name: string
      Idl: Idl
      Compiled: Compiled
      HostedDraw: Map<string, Random -> JVal> }

let private certified: Certified list =
    let compiled =
        [ "document",
          { Decode = fun s -> DocGenerated.decodeNode s |> Result.map box
            Encode = fun o -> DocGenerated.encodeNode (unbox o)
            Hosted = Map.empty }
          "score",
          { Decode = fun s -> ScoreGenerated.decodeNode s |> Result.map box
            Encode = fun o -> ScoreGenerated.encodeNode (unbox o)
            Hosted = Map.empty }
          "reference",
          { Decode = fun s -> ReferenceGenerated.decodeNode s |> Result.map box
            Encode = fun o -> ReferenceGenerated.encodeNode (unbox o)
            Hosted = Map.ofList [ "encSeries", (fun o -> ReferencePrelude.encSeries (unbox o)) ] } ]
        |> Map.ofList

    vocabularies
    |> List.map (fun v ->
        { Name = v.Name
          Idl = v.Idl
          Compiled = compiled[v.Name]
          HostedDraw = v.HostedDraw })

/// Run a harness under node; `None` when node is not on PATH.
let private runNode (script: string) : string option =
    let tmp =
        Path.Combine(Path.GetTempPath(), sprintf "fuaran-three-host-%s.mjs" (Guid.NewGuid().ToString "N"))

    File.WriteAllText(tmp, script)

    try
        match ChildProcess.run (ChildProcess.command "node" ("\"" + tmp + "\"")) with
        | Error _ -> None
        | Ok p ->
            let stdout = p.Stdout
            let stderr = p.Stderr

            if p.Exit <> 0 then
                failtestf "node failed running the three-host harness: %s" stderr

            Some stdout
    finally
        try
            File.Delete tmp
        with _ ->
            ()

/// The deep equality the TypeScript leg judges VALUE by: numbers by value with `NaN` equal to
/// itself, and an object's members order-free (a map's value is its key set). A member that
/// carries no data is the same as an absent one — `undefined`, and the stand-ins a sentinel or
/// host-only slot takes (the value emitter writes a function, the decoder `null`), which is the
/// `valueKey` rule that a closure slot is not data.
let private tsDeepEqual =
    """
function __eq(x, y) {
  if (typeof x === 'number' && typeof y === 'number') return x === y || (Number.isNaN(x) && Number.isNaN(y));
  if (typeof x === 'function' && typeof y === 'function') return true;
  if (x === y) return true;
  if (x === null || y === null || typeof x !== 'object' || typeof y !== 'object') return false;
  if (Array.isArray(x) !== Array.isArray(y)) return false;
  if (Array.isArray(x)) return x.length === y.length && x.every((v, i) => __eq(v, y[i]));
  const data = (o) => Object.keys(o).filter(k => o[k] !== undefined && o[k] !== null && typeof o[k] !== 'function');
  const kx = data(x);
  const ky = data(y);
  if (kx.length !== ky.length) return false;
  return kx.every(k => Object.prototype.hasOwnProperty.call(y, k) && __eq(x[k], y[k]));
}
"""

/// The TypeScript leg's answer for one vector: the bytes it writes for the AUTHORED value, and
/// either its refusal of the interpreter's bytes or the bytes it re-encodes them to beside
/// whether the value it decoded equals the interpreter's decoded value.
type private TsResult =
    { Authored: string
      Decoded: Result<string * bool, string>
      Shown: string }

let private tsLeg (idl: Idl) (rows: (IdlValue * IdlValue * string) list) : Map<int, TsResult> option =
    let lit (v: IdlValue) =
        match Gen.typescriptValue (checkedOf idl) TNode v with
        | Ok src -> src
        | Error e -> failtestf "the TypeScript value emitter refused %A: %s" v (CodegenError.describe e)

    let tsModule =
        match Gen.typescriptModule (checkedOf idl) (idl.Kinds |> List.map _.Tag) with
        | Ok src -> src
        | Error e -> failtestf "TypeScript codegen refused: %s" (CodegenError.describe e)

    let vectors =
        rows
        |> List.mapi (fun i (authored, decoded, bytes) ->
            sprintf
                "  [%d, %s, %s, %s],"
                i
                (lit authored)
                (lit decoded)
                (Canonical.write Rendering.CrossHost (JStr bytes)))
        |> String.concat "\n"

    let harness =
        tsModule
        + "\n"
        + tsDeepEqual
        + "\nconst __vectors = [\n"
        + vectors
        + "\n];\n"
        + "const __msg = (e) => (e && e.message ? e.message : String(e));\n"
        + "const __show = (v) => JSON.stringify(v, (k, x) => typeof x === 'function' ? '<fn>' : (typeof x === 'number' && !Number.isFinite(x)) ? String(x) : x);\n"
        + "for (const [i, a, d, b] of __vectors) {\n"
        + "  const out = { i };\n"
        + "  try { out.enc = encodeNode(a); } catch (e) { out.enc = 'THREW: ' + __msg(e); }\n"
        + "  const r = decodeNode(b);\n"
        + "  if (!r.ok) { out.refused = JSON.stringify(r.error); } else {\n"
        + "    try { out.re = encodeNode(r.value); } catch (e) { out.re = 'THREW: ' + __msg(e); }\n"
        + "    out.eq = __eq(r.value, d);\n"
        + "    if (!out.eq) { out.got = __show(r.value); out.want = __show(d); }\n"
        + "  }\n"
        + "  console.log(JSON.stringify(out));\n"
        + "}\n"

    runNode harness
    |> Option.map (fun stdout ->
        stdout.Replace("\r\n", "\n").Split('\n')
        |> Array.filter (fun l -> l <> "")
        |> Array.map (fun line ->
            use doc = Text.Json.JsonDocument.Parse line
            let root = doc.RootElement
            let str (name: string) = root.GetProperty(name).GetString()

            let decoded =
                match root.TryGetProperty "refused" with
                | true, r -> Error(r.GetString())
                | _ -> Ok(str "re", root.GetProperty("eq").GetBoolean())

            root.GetProperty("i").GetInt32(),
            let shown =
                match root.TryGetProperty "got", root.TryGetProperty "want" with
                | (true, g), (true, w) ->
                    sprintf " (TS read %s, the interpreter's value is %s)" (g.GetString()) (w.GetString())
                | _ -> ""

            { Authored = str "enc"
              Decoded = decoded
              Shown = shown })
        |> Map.ofArray)

let private noNode = "node is not on PATH: the TypeScript leg did not run"

/// One vocabulary through the interpreter and the compiled F# module, and through the TypeScript
/// host where `typescript` asks for it. Returns every divergence, each naming the vector's index,
/// the host and what differed — empty is the pass — and how many vectors reached the compiled leg
/// (and the TypeScript one, where it ran).
let private differentialOver (typescript: bool) (c: Certified) (vectors: IdlValue list) : string list * int =
    let idl = c.Idl
    let key = valueKey idl TNode

    let interp =
        vectors
        |> List.mapi (fun i v ->
            match Encode.encode idl v with
            | Error m -> i, v, Error("interpreter encode refused: " + m)
            | Ok bytes ->
                match Decode.decode idl bytes with
                | Error m -> i, v, Error(sprintf "interpreter refused its own bytes %s: %s" bytes m)
                | Ok d -> i, v, Ok(bytes, d))

    let interpFindings =
        interp
        |> List.collect (fun (i, v, r) ->
            match r with
            | Error m -> [ sprintf "#%d %s" i m ]
            | Ok(bytes, d) ->
                [ if key d <> key v then
                      sprintf "#%d interpreter VALUE: authored %s, decoded %s" i (key v) (key d)
                  match Encode.encode idl d with
                  | Ok again when again = bytes -> ()
                  | Ok again -> sprintf "#%d interpreter re-encode: %s then %s" i bytes again
                  | Error m -> sprintf "#%d interpreter re-encode refused: %s" i m ])

    let ok =
        interp
        |> List.choose (fun (i, v, r) ->
            match r with
            | Ok(bytes, d) -> Some(i, v, bytes, d)
            | Error _ -> None)

    let compiledFindings =
        ok
        |> List.collect (fun (i, _, bytes, d) ->
            match c.Compiled.Decode bytes with
            | Error e -> [ sprintf "#%d compiled F# refused %s: %s" i bytes (DecodeError.render e) ]
            | Ok typed ->
                [ let again = c.Compiled.Encode typed

                  if again <> bytes then
                      sprintf "#%d compiled F# BYTES: interpreter %s, F# %s" i bytes again

                  let projected = key (toIdl c.Compiled.Hosted idl TNode typed)

                  if projected <> key d then
                      sprintf "#%d compiled F# VALUE: interpreter %s, F# %s" i (key d) projected ])

    // The TypeScript leg is generated and run only where it is asked for.
    let tsResults =
        if typescript then
            Some(tsLeg idl (ok |> List.map (fun (_, v, bytes, d) -> v, d, bytes)))
        else
            None

    let tsFindings =
        match tsResults with
        | None -> []
        | Some None -> [ noNode ]
        | Some(Some results) ->
            ok
            |> List.mapi (fun row (i, _, bytes, _) ->
                match results.TryFind row with
                | None -> [ sprintf "#%d TypeScript produced no result" i ]
                | Some r ->
                    [ if r.Authored <> bytes then
                          sprintf "#%d TypeScript authoring BYTES: interpreter %s, TS %s" i bytes r.Authored
                      match r.Decoded with
                      | Error m -> sprintf "#%d TypeScript refused %s: %s" i bytes m
                      | Ok(again, eq) ->
                          if again <> bytes then
                              sprintf "#%d TypeScript BYTES: interpreter %s, TS %s" i bytes again

                          if not eq then
                              sprintf "#%d TypeScript VALUE differs from the interpreter's for %s%s" i bytes r.Shown ])
            |> List.concat

    interpFindings @ compiledFindings @ tsFindings, List.length ok

/// One vocabulary through all three hosts ([[differentialOver]]).
let private differential (c: Certified) (vectors: IdlValue list) : string list * int = differentialOver true c vectors

let private report (name: string) (findings: string list) =
    if not (List.isEmpty findings) then
        failtestf
            "%s: %d divergence(s) across the three hosts; the first ten:\n  %s"
            name
            findings.Length
            (findings |> List.truncate 10 |> String.concat "\n  ")

// ---------------------------------------------------------------------------
// The drift guards for the two compiled fixtures this phase adds.
// ---------------------------------------------------------------------------

let private driftGuard (rel: string) (modName: string) (sup: GenSupport) (idl: Idl) =
    let path = Snapshots.repoFile rel

    if not (File.Exists path) then
        failtestf "%s not found — regenerate with: dotnet run --project tools/Fuaran.Core.Tools -- render generated" rel

    match Gen.fsharpModuleWith sup modName (checkedOf idl) (idl.Kinds |> List.map _.Tag) with
    | Error e -> failtestf "codegen refused %s: %s" rel (CodegenError.describe e)
    | Ok src ->
        Expect.equal
            (File.ReadAllText(path).Replace("\r\n", "\n"))
            src
            (sprintf
                "the generator no longer reproduces %s byte-for-byte — regenerate it with: dotnet run --project tools/Fuaran.Core.Tools -- render generated"
                rel)

[<Tests>]
let compiledFixtures =
    testList
        "Revision 303 — every certification vocabulary's generated F# compiles"
        [ testCase "drift guard: the generator still reproduces the committed ScoreGenerated.fs" (fun _ ->
              driftGuard
                  "tests/Fuaran.Core.Idl.Tests/ScoreGenerated.fs"
                  "Fuaran.Core.Tests.ScoreGenerated"
                  GenSupport.Empty
                  ScoreDomainIdl.scoreIdl)

          testCase "drift guard: the generator still reproduces the committed ReferenceGenerated.fs" (fun _ ->
              driftGuard
                  "tests/Fuaran.Core.Idl.Tests/ReferenceGenerated.fs"
                  "Fuaran.Core.Tests.ReferenceGenerated"
                  ReferenceIdl.support.Support
                  ReferenceIdl.refIdl)

          testCase "a field-less kind is a marker type: it constructs, encodes and decodes" (fun _ ->
              let markers =
                  ScoreDomainIdl.scoreIdl.Kinds |> List.filter (fun k -> List.isEmpty k.Fields)

              Expect.isGreaterThanOrEqual markers.Length 5 "the score vocabulary carries its five marker kinds"

              let node = ScoreGenerated.mkFermata "f1"
              let bytes = ScoreGenerated.encodeNode node

              Expect.equal
                  (Encode.encode ScoreDomainIdl.scoreIdl (VNode("f1", "Fermata", [])))
                  (Ok bytes)
                  "the compiled host and the interpreter write one marker node"

              match ScoreGenerated.decodeNode bytes with
              | Ok back -> Expect.equal (ScoreGenerated.encodeNode back) bytes "and it reads back as itself"
              | Error e -> failtestf "the compiled host refused its own marker node: %s" (DecodeError.render e))

          testCase "a field-less RECORD is a marker type too, in the one type emitter" (fun _ ->
              let idl =
                  { ScoreDomainIdl.scoreIdl with
                      Records =
                          { Name = "Empty"
                            Params = []
                            Fields = []
                            Annotations = Annotations.Empty
                            Inline = false }
                          :: ScoreDomainIdl.scoreIdl.Records }

              match Gen.fsharpTypes (checkedOf idl) with
              | Ok src ->
                  Expect.stringContains src "Empty =\n    | Empty" "a marker type, not `{ }`"
                  Expect.isFalse (src.Contains "{\n\n    }") "no empty record body anywhere"
              | Error e -> failtestf "the type emitter refused: %s" (CodegenError.describe e)) ]

// ---------------------------------------------------------------------------
// The standing differential.
// ---------------------------------------------------------------------------

let private agreeOn (c: Certified) =
    testCase
        (sprintf "%s: interpreter, compiled F# and TypeScript agree on every drawn and adversarial vector" c.Name)
        (fun _ ->
            let vectors = vectorsFor c.Idl c.HostedDraw (seedOf c.Name) perVocabulary
            let findings, compared = differential c vectors

            if findings = [ noNode ] then
                skiptest "node not on PATH — the three-way differential's TypeScript leg cannot run"

            report c.Name findings

            Expect.equal compared (2 * perVocabulary) "every vector reached all three hosts (none refused at encode)")

// ---------------------------------------------------------------------------
// Revision 732 — the parameterised records' vocabulary in the differential, in each wire configuration
// the certification vocabularies above run (the default; and a `kind` discriminator, the kind merged
// into the envelope, members in declared order). The interpreter, the compiled F# module and the
// generated TypeScript module (run under node) are held to one another by value and by bytes in both
// directions.
// ---------------------------------------------------------------------------

/// The parameterised records' vocabulary under each wire configuration, with its compiled module.
let private parameterised: (Certified * (string * IdlValue * string) list) list =
    let compiled =
        [ "default",
          { Decode = fun s -> ParameterisedRecordsGenerated.decodeNode s |> Result.map box
            Encode = fun o -> ParameterisedRecordsGenerated.encodeNode (unbox o)
            Hosted = Map.empty }
          "flat",
          { Decode = fun s -> ParameterisedRecordsFlatGenerated.decodeNode s |> Result.map box
            Encode = fun o -> ParameterisedRecordsFlatGenerated.encodeNode (unbox o)
            Hosted = Map.empty } ]
        |> Map.ofList

    ParameterisedRecordsIdl.configurations
    |> List.map (fun (name, idl, documents) ->
        { Name = "parameterised records, " + name
          Idl = idl
          Compiled = compiled[name]
          HostedDraw = Map.empty },
        documents)

[<Tests>]
let parameterisedRecords =
    testList
        "Revision 732 — the interpreter, the compiled F# and the generated TypeScript agree on a parameterised record, by VALUE and by BYTES"
        [ for c, documents in parameterised do
              testCase (sprintf "%s: every pinned document is written and read back alike" c.Name) (fun _ ->
                  Expect.equal (List.length documents) 3 "one document per kind"

                  for what, value, bytes in documents do
                      Expect.equal
                          (Encode.encode c.Idl value)
                          (Ok bytes)
                          (what + ": the interpreter writes the pinned bytes")

                      match c.Compiled.Decode bytes with
                      | Error e -> failtestf "%s: compiled F# refused %s: %s" what bytes (DecodeError.render e)
                      | Ok typed ->
                          Expect.equal
                              (c.Compiled.Encode typed)
                              bytes
                              (what + ": compiled F# re-writes the pinned bytes")

                          Expect.equal
                              (valueKey c.Idl TNode (toIdl c.Compiled.Hosted c.Idl TNode typed))
                              (valueKey c.Idl TNode value)
                              (what + ": and holds the authored value")

                  // The TypeScript module writes each authored value to the pinned bytes, reads the
                  // pinned bytes to the authored value, and writes what it read to the same bytes.
                  match tsLeg c.Idl (documents |> List.map (fun (_, value, bytes) -> value, value, bytes)) with
                  | None -> skiptest "node not on PATH — the TypeScript leg of the pinned documents cannot run"
                  | Some results ->
                      Expect.equal results.Count (List.length documents) "the TypeScript leg answered every document"

                      documents
                      |> List.iteri (fun row (what, _, bytes) ->
                          Expect.equal results[row].Authored bytes (what + ": TypeScript writes the pinned bytes")

                          Expect.equal
                              results[row].Decoded
                              (Ok(bytes, true))
                              (what
                               + ": TypeScript reads the pinned bytes to the authored value and re-writes them")))

              testCase (sprintf "%s: every drawn and adversarial vector agrees, and none is refused" c.Name) (fun _ ->
                  let vectors = vectorsFor c.Idl c.HostedDraw (seedOf c.Name) perVocabulary
                  let findings, compared = differentialOver true c vectors

                  if findings = [ noNode ] then
                      skiptest "node not on PATH — the three-way differential's TypeScript leg cannot run"

                  report c.Name findings

                  // A differential every side refuses alike proves nothing: every vector answered a
                  // value on the interpreter and reached the compiled module and the TypeScript one
                  // (a row TypeScript refuses or does not answer is a finding above).
                  Expect.equal
                      (List.length vectors)
                      (2 * perVocabulary)
                      "the drawn vectors and their adversarial twins"

                  Expect.equal compared (List.length vectors) "every vector was written, read back and compared")

          testCase "the vectors reach every instantiation of the parameterised records" (fun _ ->
              // Non-degeneracy: the draw holds a value at each record the vocabulary applies, the
              // inline ones among them (by a member only they put on the wire).
              let wires =
                  let idl = ParameterisedRecordsIdl.idl

                  vectorsFor idl Map.empty (seedOf "parameterised records, default") perVocabulary
                  |> List.choose (fun v -> Encode.encode idl v |> Result.toOption)
                  |> String.concat "\n"

              for token in
                  [ "\"range\":{"
                    "\"marks\":[{"
                    "\"window\":{"
                    "\"series\":{\"points\":[{"
                    "\"sort\":{"
                    "\"$type\":\"Bounded\",\"range\":{"
                    "\"$type\":\"Local\",\"initial\":"
                    "\"stateKey\":"
                    "\"pageSize\":"
                    "\"cursor\":"
                    "\"extent\":{" ] do
                  Expect.stringContains wires token (sprintf "some vector carries %s" token)) ]

[<Tests>]
let threeWay =
    testList
        "Revision 303 — the three hosts agree by VALUE and by BYTES"
        [ for c in certified do
              agreeOn c

          testCase "the adversarial pass reaches what it claims: sentinels, whole floats and hostile map keys" (fun _ ->
              // Non-degeneracy: a pass that planted nothing would certify nothing beyond the sampler.
              let wires =
                  certified
                  |> List.collect (fun c ->
                      vectorsFor c.Idl c.HostedDraw (seedOf c.Name) perVocabulary
                      |> List.choose (fun v -> Encode.encode c.Idl v |> Result.toOption))
                  |> String.concat "\n"

              for token in [ "\"NaN\""; "\"Infinity\""; "\"-Infinity\""; "1E+21"; "\"$type\":"; "\"\":" ] do
                  Expect.stringContains wires token (sprintf "some vector carries %s" token))

          testCase "negative control: a value change under identical bytes is caught by the value key" (fun _ ->
              // The class the differential exists for: two values, one byte string. The key keeps
              // the CASE, which bytes lose; and it lets a map's order go, which bytes cannot.
              let idl = ReferenceIdl.refIdl
              let t = TUnion("Text", [])
              let a = VUnion("Inline", [ "text", VStr "x" ])
              let b = VUnion("Lookup", [ "key", VStr "x" ])
              Expect.notEqual (valueKey idl t a) (valueKey idl t b) "distinct cases are distinct values"

              Expect.equal
                  (valueKey idl (TMap TStr) (VMap [ "b", VStr "1"; "a", VStr "2" ]))
                  (valueKey idl (TMap TStr) (VMap [ "a", VStr "2"; "b", VStr "1" ]))
                  "and a map's value is its key set, whatever order it was written or read in")

          testCase "root ops: the interpreter round-trips every drawn op by value and by bytes" (fun _ ->
              // The generated F# and TypeScript layers carry no op root — an op slot is refused by
              // their emitters (Revision 195) — so an op is certified on the interpreter here and,
              // in IdlSchemaValidatorTests, against the emitted schema.
              // Encoded under the holder vocabulary: an `Insert`'s bare kind may be the holder.
              let idl, ops = opsOf ReferenceIdl.refIdl 303 200
              Expect.equal ops.Length 200 "the holder drew an op per node"

              ops
              |> List.iteri (fun i op ->
                  match Encode.encodeOp idl op with
                  | Error m -> failtestf "op #%d did not encode: %s" i m
                  | Ok bytes ->
                      match Decode.decodeOp idl bytes with
                      | Error m -> failtestf "op #%d: the interpreter refused its own bytes %s: %s" i bytes m
                      | Ok back ->
                          Expect.equal (valueKey idl TOp back) (valueKey idl TOp op) (sprintf "op #%d by value" i)
                          Expect.equal (Encode.encodeOp idl back) (Ok bytes) (sprintf "op #%d by bytes" i)))

          testCase
              "a required-field migration pair: every host REFUSES a document missing a member it requires"
              (fun _ ->
                  // The older vocabulary did not have `Note.body`; the current one requires it. A
                  // document written under the older one must be refused by all three current hosts —
                  // never filled, never read as a different value.
                  let current = ReferenceIdl.refIdl

                  let withNote (fields: IdlField list -> IdlField list) =
                      { current with
                          Kinds =
                              current.Kinds
                              |> List.map (fun k ->
                                  if k.Tag = "Note" then
                                      { k with Fields = fields k.Fields }
                                  else
                                      k) }

                  let older = withNote (fun _ -> [])

                  let bytes =
                      match Encode.encode older (VNode("n1", "Note", [])) with
                      | Ok b -> b
                      | Error m -> failtestf "the older vocabulary did not encode: %s" m

                  // Revision 337 — refused with ONE code and ONE path: the absent member, named.
                  let missingBody =
                      Error(DecodeCode.MissingField, [ PathSegment.Key "kind"; PathSegment.Key "body" ])

                  let codeAndPath (r: Result<'T, DecodeError>) =
                      r |> Result.map ignore |> Result.mapError (fun e -> e.Code, e.Path)

                  Expect.equal
                      (codeAndPath (Decode.decodeDetailed current bytes))
                      missingBody
                      "the interpreter refuses it"

                  Expect.equal
                      (codeAndPath (ReferenceGenerated.decodeNode bytes))
                      missingBody
                      "the compiled F# host refuses it, at the same member"

                  let tsModule =
                      match Gen.typescriptModule (checkedOf current) (current.Kinds |> List.map _.Tag) with
                      | Ok src -> src
                      | Error e -> failtestf "TypeScript codegen refused: %s" (CodegenError.describe e)

                  match
                      runNode (
                          tsModule
                          + "\nconst __r = decodeNode("
                          + Canonical.write Rendering.CrossHost (JStr bytes)
                          + ");\nconsole.log(JSON.stringify(__r.ok ? 'accepted' : [__r.error.code, __r.error.path]));\n"
                      )
                  with
                  | None -> skiptest "node not on PATH"
                  | Some out ->
                      Expect.equal
                          (out.Trim())
                          """["MissingField",["kind","body"]]"""
                          "the TypeScript host refuses it, at the same member"

                  // And the other direction: a member the current vocabulary does not know is
                  // tolerated, and the value read is the one the current vocabulary declares.
                  let newer =
                      withNote (fun fs ->
                          fs
                          @ [ { Name = "zz"
                                Type = TStr
                                Opt = Required
                                Aliases = []
                                Keyed = false
                                Presence = None
                                Annotations = Annotations.Empty } ])

                  let body = "body", VUnion("Inline", [ "text", VStr "t" ])
                  let note = VNode("n1", "Note", [ body ])

                  let newerBytes =
                      match Encode.encode newer (VNode("n1", "Note", [ body; "zz", VStr "extra" ])) with
                      | Ok b -> b
                      | Error m -> failtestf "the newer vocabulary did not encode: %s" m

                  match Decode.decode current newerBytes, ReferenceGenerated.decodeNode newerBytes with
                  | Ok d, Ok typed ->
                      Expect.equal
                          (valueKey current TNode d)
                          (valueKey current TNode note)
                          "the interpreter reads the declared value"

                      Expect.equal
                          (valueKey current TNode (toIdl Map.empty current TNode typed))
                          (valueKey current TNode note)
                          "and so does the compiled F# host"
                  | other -> failtestf "a member the vocabulary does not declare was refused: %A" other) ]

// ---------------------------------------------------------------------------
// Revision 747 (DECISIONS.md D307) — a member written at its default is left out of the document, and each
// host restores it. The draws above rarely land on a default, so every committed vocabulary's draws are
// run again with each omit-at-default member of the node at its declared default.
// ---------------------------------------------------------------------------

/// A drawn node with every omit-at-default member of its kind and of its envelope at its default.
let private atDefaults (idl: Idl) (v: IdlValue) : IdlValue =
    let reset (decl: IdlField list) (fields: (string * IdlValue) list) =
        let defaults =
            decl
            |> List.choose (fun f ->
                match f.Opt with
                | OmitDefault d -> Some(f.Name, d)
                | _ -> None)

        (fields
         |> List.map (fun (n, x) ->
             n,
             defaults
             |> List.tryFind (fst >> (=) n)
             |> Option.map snd
             |> Option.defaultValue x))
        @ (defaults |> List.filter (fun (n, _) -> not (List.exists (fst >> (=) n) fields)))

    let kindFields tag =
        idl.Kinds
        |> List.tryFind (fun k -> k.Tag = tag)
        |> Option.map _.Fields
        |> Option.defaultValue []

    match v with
    | VNode(id, tag, fields) -> VNode(id, tag, reset (kindFields tag) fields)
    | VNodeEnv(id, env, tag, fields) -> VNodeEnv(id, reset idl.NodeFields env, tag, reset (kindFields tag) fields)
    | other -> other

[<Tests>]
let defaultsRestored =
    testList
        "Revision 747 — a member written at its default is restored alike on the three hosts"
        [ for c in certified @ List.map fst parameterised do
              testCase (sprintf "%s: every drawn node, at its defaults, agrees by value and by bytes" c.Name) (fun _ ->
                  let vectors =
                      vectorsFor c.Idl c.HostedDraw (seedOf c.Name) perVocabulary
                      |> List.map (atDefaults c.Idl)

                  let findings, compared = differential c vectors

                  if findings = [ noNode ] then
                      skiptest "node not on PATH — the three-way differential's TypeScript leg cannot run"

                  report c.Name findings
                  Expect.equal compared (List.length vectors) "every vector was written, read back and compared") ]

// ---------------------------------------------------------------------------
// The §7 direction: the interpreter reads back what its encoder writes at a float slot.
// ---------------------------------------------------------------------------

[<Tests>]
let section7 =
    testList
        "Revision 303 — the interpreter accepts the §7 sentinels its hosts accept"
        [ testCase "a float slot decodes NaN, Infinity and -Infinity, and re-encodes them" (fun _ ->
              let idl = ReferenceIdl.refIdl

              for token, expected in [ "NaN", nan; "Infinity", infinity; "-Infinity", -infinity ] do
                  let point = VRecord [ "x", VFloat expected; "y", VFloat 1.0 ]

                  match
                      Encode.encode
                          idl
                          (VNode(
                              "m",
                              "Measure",
                              [ "label", VUnion("Inline", [ "text", VStr "t" ])
                                "origin", point
                                "raw", VOpaque
                                "series", VJson(JArr []) ]
                          ))
                  with
                  | Error m -> failtestf "the interpreter would not encode %s: %s" token m
                  | Ok wire ->
                      Expect.stringContains wire ("\"x\":\"" + token + "\"") "the encoder writes the §7 token"

                      match Decode.decode idl wire with
                      | Ok v ->
                          match v with
                          | VNode(_, _, fields) ->
                              Expect.equal
                                  (valueKey
                                      idl
                                      (TRecord("Point", []))
                                      (fields |> List.find (fun (n, _) -> n = "origin") |> snd))
                                  (valueKey idl (TRecord("Point", [])) point)
                                  (sprintf "%s reads as the non-finite float" token)
                          | other -> failtestf "decoded %A" other

                          Expect.equal (Encode.encode idl v) (Ok wire) (sprintf "%s re-encodes byte-identically" token)
                      | Error m -> failtestf "the interpreter refused the §7 token %s it wrote: %s" token m)

          testCase "§7 stops at the float slot: an int slot and a string slot do not widen" (fun _ ->
              let idl = ReferenceIdl.refIdl
              Expect.isError (Decode.value idl TInt (JStr "NaN")) "an int slot refuses the token"
              Expect.equal (Decode.value idl TStr (JStr "NaN")) (Ok(VStr "NaN")) "a string slot reads the string"
              Expect.isError (Decode.value idl TFloat (JStr "nan")) "and only the exact three tokens are sentinels")

          testCase "an artifact with a non-finite declared default reads back what it wrote" (fun _ ->
              let idl =
                  { ReferenceIdl.refIdl with
                      Defaults =
                          ReferenceIdl.refIdl.Defaults
                          @ [ { Kind = "Measure"
                                Field = "ratio"
                                Value = VFloat nan } ] }

              match Artifact.parse (Artifact.render idl) with
              | Ok back ->
                  let d = back.Idl.Defaults |> List.find (fun d -> d.Field = "ratio")

                  match d.Value with
                  | VFloat f -> Expect.isTrue (Double.IsNaN f) "the NaN default survives its own bytes"
                  | other -> failtestf "the default came back as %A" other

                  Expect.equal (Artifact.render back.Idl) (Artifact.render idl) "and renders the same bytes again"
              | Error m -> failtestf "Artifact.parse refused the artifact Artifact.render wrote: %s" m) ]

// ---------------------------------------------------------------------------
// The declaration refusals the transparent-case class rests on (Revision 292 shipped them;
// pinned here at the loading boundary this phase's acceptance names).
// ---------------------------------------------------------------------------

let private reqField (name: string) (t: IdlType) : IdlField =
    { Name = name
      Type = t
      Opt = Required
      Aliases = []
      Keyed = false
      Presence = None
      Annotations = Annotations.Empty }

[<Tests>]
let declarationRefusals =
    testList
        "Revision 303 — an object-capable transparent case and an envelope-named field are refused at ofJson"
        [ testCase "a transparent case over json is refused when the artifact is loaded" (fun _ ->
              let lit: IdlUnion =
                  { TagRule = Fuaran.Core.Idl.UnionTagRule.CaseName
                    Name = "Lit"
                    Params = []
                    Cases =
                      [ { Hosted = None
                          Tag = "Lit"
                          Fields = [ reqField "value" TJson ]
                          Annotations = Annotations.Empty }
                        { Hosted = None
                          Tag = "Ref"
                          Fields = [ reqField "name" TStr ]
                          Annotations = Annotations.Empty } ]
                    Annotations = Annotations.Empty
                    Discrimination = UnionDiscrimination.Tagged }

              let idl =
                  { ReferenceIdl.refIdl with
                      Unions = lit :: ReferenceIdl.refIdl.Unions
                      Harden =
                          { ReferenceIdl.refIdl.Harden with
                              TransparentUnions = [ "Lit", "Lit" ] } }

              match Artifact.parse (Artifact.render idl) with
              | Ok _ -> failtest "a transparent case whose payload can be an object was loaded"
              | Error m -> Expect.stringContains m "Lit" "the refusal names the case")

          testCase
              "an envelope field named id or kind is refused when the artifact is loaded, under every shape"
              (fun _ ->
                  for shape in [ NodeEnvelopeShape.NestedKind; NodeEnvelopeShape.FlatKind ] do
                      for name in [ "id"; "kind" ] do
                          let idl =
                              { ReferenceIdl.refIdl with
                                  Wire =
                                      { ReferenceIdl.refIdl.Wire with
                                          NodeEnvelope = shape
                                          Discriminator =
                                              (if shape = NodeEnvelopeShape.FlatKind then
                                                   "kind"
                                               else
                                                   "$type") }
                                  NodeFields =
                                      ReferenceIdl.refIdl.NodeFields
                                      @ [ { reqField name TStr with
                                              Opt = Optional
                                              Aliases = []
                                              Presence = None } ] }

                          Expect.isError
                              (Artifact.parse (Artifact.render idl))
                              (sprintf "an envelope field '%s' under %A" name shape)) ]

// ---------------------------------------------------------------------------
// Harden-policy entries: a declared field is never silently unsanitised.
// ---------------------------------------------------------------------------

let private policy (urls: (string * string) list) (markdown: (string * string) list) : Trust.Policy =
    { Allowlist = []
      UrlFields = Set.ofList urls
      MarkdownFields = Set.ofList markdown }

/// `refIdl` plus a kind whose `href` sits inside a RECORD — the nested-`javascript:` probe — and
/// a kind carrying a plain-string URL and a plain-string markdown body.
let private hardenIdl: Idl =
    { ReferenceIdl.refIdl with
        Records =
            { Name = "Target"
              Params = []
              Fields = [ reqField "href" TStr ]
              Annotations = Annotations.Empty
              Inline = false }
            :: ReferenceIdl.refIdl.Records
        Kinds =
            ReferenceIdl.refIdl.Kinds
            @ [ { Tag = "Anchor"
                  Category = "content"
                  Fields = [ reqField "target" (TRecord("Target", [])) ]
                  Annotations = Annotations.Empty }
                { Tag = "Plain"
                  Category = "content"
                  Fields = [ reqField "body" TStr; reqField "url" TStr ]
                  Annotations = Annotations.Empty } ] }

let private refusedEntry (r: Result<unit, CodegenError>) (entry: string) =
    match r with
    | Error(CodegenError.UnsupportedConstruct(construct, _, _)) ->
        Expect.stringContains construct entry "the refusal names the entry"
    | other -> failtestf "expected the entry %s to be refused, got %A" entry other

[<Tests>]
let hardenEntries =
    testList
        "Revision 303 — a harden-policy entry the floor cannot reach is refused"
        [ testCase "the reference policy's own entries are admitted" (fun _ ->
              Expect.isOk
                  (Trust.checkHardenPolicy ReferenceIdl.refIdl (policy [ "Link", "href" ] [ "Note", "body" ]))
                  "a Slot<str> URL and a Text markdown body are the shapes the floor rewrites")

          testCase "an entry naming no kind, or no field of it, is refused" (fun _ ->
              refusedEntry (Trust.checkHardenPolicy hardenIdl (policy [ "Nope", "href" ] [])) "'Nope', 'href'"
              refusedEntry (Trust.checkHardenPolicy hardenIdl (policy [ "Link", "nope" ] [])) "'Link', 'nope'"
              refusedEntry (Trust.checkHardenPolicy hardenIdl (policy [] [ "Note", "nope" ])) "'Note', 'nope'")

          testCase
              "an entry naming a field the floor cannot sanitise is refused (record, wrong union, host-only)"
              (fun _ ->
                  refusedEntry
                      (Trust.checkHardenPolicy hardenIdl (policy [ "Anchor", "target" ] []))
                      "'Anchor', 'target'"
                  // `Text` has no `Fixed` case: a URL entry on it would never be sanitised.
                  refusedEntry (Trust.checkHardenPolicy hardenIdl (policy [ "Link", "label" ] [])) "'Link', 'label'"
                  // `Slot` has no `Inline` case: a markdown entry on it would never be scrubbed.
                  refusedEntry (Trust.checkHardenPolicy hardenIdl (policy [] [ "Link", "href" ])) "'Link', 'href'"

                  refusedEntry
                      (Trust.checkHardenPolicy hardenIdl (policy [ "Embed", "onMount" ] []))
                      "'Embed', 'onMount'")

          testCase "the nested javascript: probe is refused rather than passed verbatim" (fun _ ->
              let node =
                  VNode("a1", "Anchor", [ "target", VRecord [ "href", VStr "javascript:alert(1)" ] ])

              match Trust.harden hardenIdl (policy [ "Anchor", "target" ] []) node with
              | Ok v -> failtestf "the policy was admitted and the probe came back %A" v
              | Error _ -> ())

          testCase "a str-typed URL or markdown field is sanitised directly" (fun _ ->
              let node =
                  VNode(
                      "p1",
                      "Plain",
                      [ "body", VStr "<script>alert(1)</script>hi"
                        "url", VStr "javascript:alert(1)" ]
                  )

              match Trust.harden hardenIdl (policy [ "Plain", "url" ] [ "Plain", "body" ]) node with
              | Ok(VNode(_, _, fields)) ->
                  let str name =
                      match fields |> List.tryFind (fun (n, _) -> n = name) with
                      | Some(_, VStr s) -> s
                      | other -> failtestf "field %s came back %A" name other

                  Expect.equal (str "url") (Sanitize.sanitizeUrlOrBlank "javascript:alert(1)") "the URL is blanked"
                  Expect.isFalse ((str "body").Contains "<script") "the markdown is scrubbed"
              | other -> failtestf "harden refused or reshaped the node: %A" other) ]

[<Tests>]
let fstarFacts =
    testList
        "Revision 303 — the F* target writes the interpreter's vectors as normaliser facts"
        [ testCase "generation diff: proofs/VocabularyVectors.fst is the generator's output" (fun _ ->
              match vectorsText () with
              | Error e -> failtestf "the F* target refused the vectors: %s" (CodegenError.describe e)
              | Ok text ->
                  let path = vectorsFile ()

                  if not (File.Exists path) then
                      failtestf
                          "%s not found — regenerate with: dotnet run --project tools/Fuaran.Core.Tools -- render fstar"
                          path

                  Expect.equal
                      (File.ReadAllText(path).Replace("\r\n", "\n"))
                      (text.Replace("\r\n", "\n"))
                      "VECTOR DRIFT: the committed facts are not what the generator writes — regenerate with: dotnet run --project tools/Fuaran.Core.Tools -- render fstar")

          testCase "every certification model carries its full set of facts, adversarial ones among them" (fun _ ->
              let models = vectorModels ()

              for m in models do
                  Expect.equal
                      m.Wires.Length
                      vectorsPerModel
                      (sprintf "%s: the target admitted enough vectors" m.Model)

              Expect.isTrue
                  (models |> List.exists (fun m -> m.Wires |> List.exists hostileKey))
                  "some fact puts a model's map member under an adversarial key"

              for m in models do
                  Expect.equal (List.distinct m.Wires) m.Wires (sprintf "%s: no fact is repeated" m.Model))

          testCase "the target REFUSES a vector its model cannot express, naming it, rather than dropping it" (fun _ ->
              // `Measure` is the reference model's one refused kind (its numeric default has no F*
              // literal): a vector holding one is refused by name, never emitted or skipped.
              let idl = ReferenceIdl.refIdl

              let wire =
                  match Encode.encode idl ReferenceIdl.measureAtDefault with
                  | Ok w -> w
                  | Error m -> failtestf "the probe did not encode: %s" m

              match
                  FStarTarget.vectorsModule
                      "Probe"
                      [ { Model = "Vocabulary"
                          Prefix = "R"
                          Idl = (checkedOf idl)
                          Wires = [ wire ] } ]
              with
              | Ok _ -> failtest "a node of a kind the model does not declare was emitted into a fact"
              | Error e ->
                  let said = CodegenError.describe e
                  Expect.stringContains said "vector 0" "the refusal names the vector"
                  Expect.stringContains said "Measure" "and the kind") ]

// ---------------------------------------------------------------------------
// Revision 304 — an int slot's RANGE, at every int slot the certification vocabularies carry.
//
// The vectors above are AUTHORED values, and an authored `VInt` is a 32-bit int, so no vector
// ever put an integral number outside that range on the wire — and the generated TypeScript
// decoder accepted one (2^31, say) that the interpreter and the compiled F# host refuse. The
// evolution differential found it by narrowing a float slot to `int`; this block reaches the
// same class at any int slot. Each vector is a drawn node whose FIRST int slot is set to a
// marker, encoded, and the marker's digits replaced by an out-of-range literal: all three hosts
// must refuse. The control is the same bytes with the marker left in, which all three accept,
// so a refusal here is about the range and nothing else.
// ---------------------------------------------------------------------------

/// A value no sampler draws, so its digits locate the planted slot in the bytes.
let private intMarker = 1987654321

let private outOfRangeInts = [ "2147483648"; "-2147483649"; "9007199254740992" ]

/// The node with its first int slot (in the walk's order) set to the marker; `None` when the
/// node carries no int slot on the wire.
let private plantMarker (idl: Idl) (v: IdlValue) : IdlValue option =
    let mutable planted = false

    let out =
        rewrite
            idl
            (fun t x ->
                match t, x with
                | TInt, VInt _ when not planted ->
                    planted <- true
                    Some(VInt intMarker)
                | _ -> None)
            TNode
            v

    if planted then Some out else None

/// The TypeScript decoder of `idl` over raw documents: `true` per document it accepted.
let private tsAccepts (idl: Idl) (docs: string list) : bool list option =
    let tsModule =
        match Gen.typescriptModule (checkedOf idl) (idl.Kinds |> List.map _.Tag) with
        | Ok src -> src
        | Error e -> failtestf "TypeScript codegen refused: %s" (CodegenError.describe e)

    let harness =
        tsModule
        + "\nconst __docs = [\n"
        + (docs
           |> List.map (fun d -> "  " + Canonical.write Rendering.CrossHost (JStr d) + ",")
           |> String.concat "\n")
        + "\n];\n"
        + "for (const d of __docs) console.log(decodeNode(d).ok ? 'ok' : 'refused');\n"

    runNode harness
    |> Option.map (fun out ->
        out.Replace("\r\n", "\n").Split('\n')
        |> Array.filter (fun l -> l <> "")
        |> Array.map (fun l -> l = "ok")
        |> List.ofArray)

[<Tests>]
let intRange =
    testList
        "Revision 304 — every host refuses an integral number outside the int range at an int slot"
        [ testCase "an out-of-range integer at an int slot is refused by all three hosts; the in-range control by none"
          <| fun _ ->
              let rows =
                  [ for c in certified do
                        for v in vectorsFor c.Idl c.HostedDraw (seedOf c.Name) 60 do
                            match plantMarker c.Idl v with
                            | None -> ()
                            | Some planted ->
                                match Encode.encode c.Idl planted with
                                | Error _ -> ()
                                | Ok bytes ->
                                    let marker = string intMarker
                                    // Exactly one occurrence, so the replacement lands at the slot.
                                    if bytes.Split(marker).Length = 2 then
                                        yield c, bytes, [ for lit in outOfRangeInts -> bytes.Replace(marker, lit) ] ]

              let vocabularies = rows |> List.map (fun (c, _, _) -> c.Name) |> List.distinct

              Expect.isGreaterThan
                  rows.Length
                  20
                  (sprintf "vectors reached an int slot (in %s)" (String.concat ", " vocabularies))

              let findings =
                  [ for (c, control, bad) in rows do
                        if Result.isError (Decode.decode c.Idl control) then
                            yield sprintf "%s: the interpreter refused the in-range control %s" c.Name control

                        if Result.isError (c.Compiled.Decode control) then
                            yield sprintf "%s: the compiled F# host refused the in-range control %s" c.Name control

                        for b in bad do
                            if Result.isOk (Decode.decode c.Idl b) then
                                yield sprintf "%s: the interpreter ACCEPTED %s" c.Name b

                            if Result.isOk (c.Compiled.Decode b) then
                                yield sprintf "%s: the compiled F# host ACCEPTED %s" c.Name b ]

              report "int range (interpreter and compiled F#)" findings

              let tsFindings =
                  [ for c in certified do
                        let mine = rows |> List.filter (fun (r, _, _) -> r.Name = c.Name)

                        if not mine.IsEmpty then
                            let docs = mine |> List.collect (fun (_, control, bad) -> control :: bad)

                            match tsAccepts c.Idl docs with
                            | None -> yield noNode
                            | Some answers ->
                                let expected =
                                    mine
                                    |> List.collect (fun (_, _, bad) -> true :: (bad |> List.map (fun _ -> false)))

                                for (d, want, got) in List.zip3 docs expected answers do
                                    if want <> got then
                                        yield
                                            sprintf
                                                "%s: TypeScript %s %s"
                                                c.Name
                                                (if got then "ACCEPTED" else "refused the control")
                                                d ]

              if tsFindings |> List.contains noNode then
                  skiptest "node not on PATH — the TypeScript leg of the int-range block cannot run"

              report "int range (TypeScript)" tsFindings ]

// ---------------------------------------------------------------------------
// Revision 513 — the interpreter's readers switch on one lowering.
// ---------------------------------------------------------------------------

/// The lines of `src/Fuaran.Core.Idl/<file>` that are code, not comment.
let private codeLines (file: string) : (int * string) list =
    File.ReadAllLines(Snapshots.repoFile ("src/Fuaran.Core.Idl/" + file))
    |> Array.toList
    |> List.mapi (fun i l -> i + 1, l)
    |> List.filter (fun (_, l) -> not (l.TrimStart().StartsWith "//"))

/// A match arm on a declared `IdlType` case: what the lowering exists to decide once.
let private idlTypeArm =
    Text.RegularExpressions.Regex
        @"^\s*\|\s*\(?T(Str|Int|Bool|Float|Enum|Union|Var|Node|List|Closure|Fn|Opaque|Json|Hosted|Record|Map|Kind|Op|Int64|Decimal|Bytes|TimeOfDay|Duration|Tuple|Set|KeyedMap)\b"

/// The findings the guard reports over `files`: an `IdlType` arm in a reader, and a sentinel
/// spelled outside the lowering.
let private loweringFindings (files: string list) (sentinelOwners: string list) : string list =
    [ for file in files do
          for n, l in codeLines file do
              if idlTypeArm.IsMatch l then
                  sprintf "%s:%d matches on a declared IdlType case: %s" file n (l.Trim())

      for file in sentinelOwners do
          for n, l in codeLines file do
              if l.Contains "\"<closure>\"" || l.Contains "\"<opaque>\"" then
                  sprintf "%s:%d spells a sentinel the lowering owns: %s" file n (l.Trim()) ]

[<Tests>]
let oneLowering =
    testList
        "Revision 513 — the encoder, the decoder and the sampler switch on the one lowered wire form"
        [ testCase
              "no reader re-derives a wire form from the declared type, and the sentinels are spelled once"
              (fun _ ->
                  let readers = [ "Encode.fs"; "Decode.fs"; "Sample.fs" ]

                  let sentinelOwners =
                      [ "Encode.fs"; "Decode.fs"; "Sample.fs"; "Declare.fs"; "Artifact.fs" ]

                  let findings = loweringFindings readers sentinelOwners

                  Expect.isEmpty
                      findings
                      "a reader switches on WireForm.ofType (WireForm.fs), never on the declared IdlType: \
                   a second derivation is how the hosts came to disagree about one slot"

                  // The guard sees what it guards: the lowering itself is full of declared-type arms and
                  // spells both sentinels, so the same sweep over it must report both kinds of finding.
                  let control = loweringFindings [ "WireForm.fs" ] [ "WireForm.fs" ]

                  Expect.isTrue
                      (control |> List.exists (fun f -> f.Contains "IdlType case"))
                      "control: the sweep finds the declared-type arms in WireForm.fs"

                  Expect.isTrue
                      (control |> List.exists (fun f -> f.Contains "sentinel"))
                      "control: the sweep finds the sentinel spellings in WireForm.fs") ]

// ---------------------------------------------------------------------------
// Revision 550 — what a derived seam codec needs, shown on one test vocabulary across the three
// hosts: the tag-naming rule, the codec-only module over host-declared types, the typed hosted
// decoder (at a slot and at a CASE, the query predicate's three-member literal over a two-field
// host case), the generic payload, and the strict-members reading.
// ---------------------------------------------------------------------------

module private Seam550 =
    let private ann = Annotations.Empty

    let private fld name t opt : IdlField =
        { Name = name
          Type = t
          Opt = opt
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = ann }

    let private req name t = fld name t Required

    let private case tag fields : IdlUnionCase =
        { Tag = tag
          Fields = fields
          Annotations = ann
          Hosted = None }

    let private union name ps cases : IdlUnion =
        { Name = name
          Params = ps
          Cases = cases
          Annotations = ann
          TagRule = UnionTagRule.LowerFirst
          Discrimination = UnionDiscrimination.Tagged }

    let typed (fs: string) (enc: string) (dec: string) : HostedCodec =
        { FSharp = fs
          Encode = enc
          Decode = dec
          Wire = None
          Format = None
          Refusal = HostedRefusal.Typed }

    let placement =
        union
            "Placement"
            []
            [ case "BuildTime" []
              case "Server" []
              case "ClientIsland" [ req "island" (TEnum "IslandKind") ] ]

    let deferred =
        union
            "Deferred"
            [ "T" ]
            [ case "Pending" []
              case "Ready" [ req "value" (TVar "T") ]
              case "Failed" [ req "message" TStr ] ]

    let fault =
        union
            "Fault"
            []
            [ case
                  "EmptySpace"
                  [ req "addr" TStr
                    req "space" (THosted(typed "Host.Space" "Host.encSpace" "Host.decSpace")) ]
              case "NonFiniteBound" [ req "addr" TStr ] ]

    /// Query's `ColumnPredicate` shape: `equalTo` writes `column`, `type` and `value`, three members
    /// over a host case of two fields, the value read at the type its sibling states.
    let predicate =
        union
            "Predicate"
            []
            [ { case "EqualTo" [ req "column" TStr; req "type" (TEnum "ColType"); req "value" TJson ] with
                  Hosted = Some(typed "string * Host.Cell" "Host.encCompared" "Host.decEqualTo") }
              case "IsNull" [ req "column" TStr ] ]

    let window: IdlRecord =
        { Name = "Window"
          Params = []
          Fields = [ req "start" TInt; fld "label" TStr Optional ]
          Annotations = ann
          Inline = false }

    let idl: Idl =
        { Kinds =
            [ { Tag = "Holder"
                Category = ""
                Fields =
                  [ req "placement" (TUnion("Placement", []))
                    req "deferred" (TUnion("Deferred", [ TInt ]))
                    req "window" (TRecord("Window", [])) ]
                Annotations = ann }
              { Tag = "Seams"
                Category = ""
                Fields = [ req "fault" (TUnion("Fault", [])); req "predicate" (TUnion("Predicate", [])) ]
                Annotations = ann } ]
          Unions = [ placement; deferred; fault; predicate ]
          Enums =
            [ Declare.enumWith "IslandKind" [ "Pyodide", "pyodide"; "Fable", "fable"; "Js", "js" ]
              Declare.enumWith "ColType" [ "Int", "int"; "Str", "string" ] ]
          Records = [ window ]
          Defaults = []
          NodeFields = []
          Ops = []
          Wire = WireShape.Default
          Harden = HardenPolicy.Undeclared
          Contracts = [] }

    /// The host declarations the codec-only module is generated against: one with qualified access,
    /// one without, a generic, a record, and the two host codecs.
    let hostSource =
        """module Host =
    type IslandKind =
        | Pyodide
        | Fable
        | Js

    type ColType =
        | Int
        | Str

    [<RequireQualifiedAccess>]
    type Placement =
        | BuildTime
        | Server
        | ClientIsland of island: IslandKind

    type Deferred<'T> =
        | Pending
        | Ready of value: 'T
        | Failed of message: string

    type Window = { Start: int; Label: string option }
    type Space = { Lo: int }

    [<RequireQualifiedAccess>]
    type Fault =
        | EmptySpace of addr: string * space: Space
        | NonFiniteBound of addr: string

    type Cell =
        | I of int
        | S of string

    [<RequireQualifiedAccess>]
    type Predicate =
        | EqualTo of column: string * literal: Cell
        | IsNull of column: string

    let encSpace (s: Space) : JVal = JObj [ "lo", JInt s.Lo ]

    let decSpace (j: JVal) : Result<Space, DecodeError> =
        Decoder.field "lo" Decoder.int j |> Result.map (fun lo -> { Lo = lo })

    let encCompared (column: string, cell: Cell) : (string * JVal) list =
        [ "column", JStr column
          "type", JStr(match cell with I _ -> "int" | S _ -> "string")
          "value", (match cell with I i -> JInt i | S s -> JStr s) ]

    let decEqualTo (j: JVal) : Result<string * Cell, DecodeError> =
        Decoder.field "column" Decoder.str j
        |> Result.bind (fun column ->
            Decoder.field "type" Decoder.str j
            |> Result.bind (fun ty ->
                Decoder.field
                    "value"
                    (fun v ->
                        match ty, v with
                        | "int", JInt i -> Ok(I i)
                        | "string", JStr s -> Ok(S s)
                        | _ -> Error(DecodeError.make DecodeCode.OutOfRange ("a " + ty + " value") "a literal of another type"))
                    j
                |> Result.map (fun cell -> column, cell)))
"""

    let request: CodecOnly =
        { Roots = [ "Placement"; "Deferred"; "Window"; "Fault"; "Predicate" ]
          HostTypes =
            Map.ofList
                [ "IslandKind", "Host.IslandKind"
                  "ColType", "Host.ColType"
                  "Placement", "Host.Placement"
                  "Deferred", "Host.Deferred"
                  "Window", "Host.Window"
                  "Fault", "Host.Fault"
                  "Predicate", "Host.Predicate" ] }

    let rootType (root: string) : IdlType =
        match root with
        | "Deferred" -> TUnion("Deferred", [ TInt ])
        | "Window" -> TRecord("Window", [])
        | r -> TUnion(r, [])

    /// The generated module's reader and writer of `root`, as script source.
    let private fsReader (root: string) (strict: bool) =
        let suffix = if strict then "Strict" else ""

        match root with
        | "Deferred" -> sprintf "decodeDeferred%s (Decoder.int)" suffix
        | r -> sprintf "decode%s%s" r suffix

    let private fsWriter (root: string) =
        match root with
        | "Deferred" -> "encodeDeferred JInt"
        | r -> "encode" + r

    /// Run the codec-only module under `dotnet fsi` over `(root, document)` rows: per row, the bytes
    /// the module re-encodes the lenient read to (or its refusal, rendered), then the strict read's
    /// verdict. `None` without `dotnet`.
    let fsharpLeg (rows: (string * string) list) : (string * string) list option =
        let moduleText =
            match Gen.fsharpCodecModule GenSupport.Empty request "Seam550Codec" (checkedOf idl) with
            | Ok m -> m
            | Error e -> failtestf "the codec-only module was refused: %s" (CodegenError.describe e)

        let probe =
            rows
            |> List.map (fun (root, doc) ->
                sprintf
                    "probe (fun j -> %s j |> Result.map (%s)) (%s) %s"
                    (fsReader root false)
                    (fsWriter root)
                    (fsReader root true)
                    (Canonical.write Rendering.CrossHost (JStr doc)))
            |> String.concat "\n"

        let dll (name: string) =
            "#r @\"" + Path.Combine(AppContext.BaseDirectory, name) + "\"\n"

        let script =
            dll "Fuaran.Core.Text.dll"
            + dll "Fuaran.Core.Wire.dll"
            + "open Fuaran.Core\n"
            + hostSource
            + "\n"
            + moduleText.Replace("module Seam550Codec\n", "")
            + "\n\nlet probe (lenient: JVal -> Result<JVal, DecodeError>) (strict: JVal -> Result<'a, DecodeError>) (doc: string) =\n"
            + "    let j = match Json.parse doc with Ok j -> j | Error m -> failwith m\n"
            + "    let show r = match r with Ok _ -> \"ok\" | Error e -> DecodeError.render e\n"
            + "    let first = match lenient j with Ok v -> Canonical.write Rendering.CrossHost v | Error e -> DecodeError.render e\n"
            + "    printfn \"%s\\t%s\" first (show (strict j))\n\n"
            + probe
            + "\n"

        let path =
            Path.Combine(Path.GetTempPath(), sprintf "fuaran-550-%s.fsx" (Guid.NewGuid().ToString "N"))

        File.WriteAllText(path, script)

        try
            match ChildProcess.run (ChildProcess.command "dotnet" ("fsi \"" + path + "\"")) with
            | Error _ -> None
            | Ok p when p.Exit <> 0 -> failtestf "the codec-only module did not run: %s\n%s" p.Stderr p.Stdout
            | Ok p ->
                p.Stdout.Replace("\r\n", "\n").Split('\n')
                |> Array.filter (fun l -> l <> "")
                |> Array.map (fun l ->
                    match l.Split('\t') with
                    | [| a; b |] -> a, b
                    | _ -> failtestf "unexpected probe line: %s" l)
                |> List.ofArray
                |> Some
        finally
            try
                File.Delete path
            with _ ->
                ()

    /// The interpreter's readings of one row: the lenient read (as the bytes `written` — the document
    /// with any member the reading drops left out — or its refusal) and the strict verdict, in the F#
    /// leg's spelling.
    let interpreterLeg (root: string, doc: string) (written: string) : string * string =
        let t = rootType root

        let j =
            match Json.parse doc with
            | Ok j -> j
            | Error m -> failtestf "%s" m

        let first =
            match Decode.valueDetailed idl t j with
            | Error e -> DecodeError.render e
            | Ok _ -> Canonical.write Rendering.CrossHost (Result.defaultWith failwith (Json.parse written))

        let strict =
            match Decode.valueStrictDetailed idl t j with
            | Ok _ -> "ok"
            | Error e -> DecodeError.render e

        first, strict

    /// Documents every host must read and write back byte-for-byte: each case of each root, with the
    /// predicate literal in query's pinned shape.
    let accepted: (string * string) list =
        [ "Placement", "{\"$type\":\"buildTime\"}"
          "Placement", "{\"$type\":\"server\"}"
          "Placement", "{\"$type\":\"clientIsland\",\"island\":\"pyodide\"}"
          "Deferred", "{\"$type\":\"pending\"}"
          "Deferred", "{\"$type\":\"ready\",\"value\":7}"
          "Deferred", "{\"$type\":\"failed\",\"message\":\"boom\"}"
          "Window", "{\"label\":\"w\",\"start\":3}"
          "Window", "{\"start\":-1}"
          "Fault", "{\"$type\":\"emptySpace\",\"addr\":\"a\",\"space\":{\"lo\":2}}"
          "Fault", "{\"$type\":\"nonFiniteBound\",\"addr\":\"b\"}"
          "Predicate", "{\"$type\":\"equalTo\",\"column\":\"c\",\"type\":\"int\",\"value\":1}"
          "Predicate", "{\"$type\":\"equalTo\",\"column\":\"c\",\"type\":\"string\",\"value\":\"x\"}"
          "Predicate", "{\"$type\":\"isNull\",\"column\":\"c\"}" ]

    /// One undeclared member per object shape, nested ones included: both readings agree that the
    /// lenient one reads past it and the strict one refuses it at that member.
    let undeclared: (string * string * string) list =
        [ "Placement",
          "{\"$type\":\"clientIsland\",\"island\":\"js\",\"actor\":\"m\"}",
          "{\"$type\":\"clientIsland\",\"island\":\"js\"}"
          "Deferred", "{\"$type\":\"failed\",\"message\":\"m\",\"code\":1}", "{\"$type\":\"failed\",\"message\":\"m\"}"
          "Window", "{\"start\":1,\"extra\":true}", "{\"start\":1}"
          "Fault",
          "{\"$type\":\"nonFiniteBound\",\"addr\":\"b\",\"space\":{}}",
          "{\"$type\":\"nonFiniteBound\",\"addr\":\"b\"}"
          "Predicate",
          "{\"$type\":\"isNull\",\"column\":\"c\",\"text\":\"x\"}",
          "{\"$type\":\"isNull\",\"column\":\"c\"}" ]

[<Tests>]
let seamCodecs550 =
    testList
        "Revision 550 - a derived seam codec, across the three hosts"
        [ testCase "the test vocabulary is well-formed and its artifact keeps every new declaration" (fun _ ->
              Expect.isEmpty (Declare.errors Seam550.idl) "the vocabulary is admitted"

              match Artifact.parse (Artifact.render Seam550.idl) with
              | Error m -> failtestf "the artifact did not read back: %s" m
              | Ok back ->
                  Expect.equal
                      back
                      (checkedOf (Artifact.canonicalise Seam550.idl))
                      "the tag rule, the typed refusals and the case codec round-trip")

          testCase "the interpreter and the TypeScript host agree on every drawn node, under the tag rule" (fun _ ->
              let tags = [ "Holder" ]

              let vectors =
                  match Sample.trySampleNodes Seam550.idl tags 550 120 with
                  | Ok vs -> vs
                  | Error f -> failtestf "the sampler refused: %A" f

              let rows =
                  vectors
                  |> List.map (fun v ->
                      match Encode.encode Seam550.idl v with
                      | Error m -> failtestf "the interpreter refused %A: %s" v m
                      | Ok bytes ->
                          match Decode.decode Seam550.idl bytes with
                          | Error m -> failtestf "the interpreter refused its own %s: %s" bytes m
                          | Ok d ->
                              Expect.equal (Encode.encode Seam550.idl d) (Ok bytes) "the interpreter round-trips"

                              Expect.equal
                                  (Decode.decodeStrictDetailed Seam550.idl bytes)
                                  (Decode.decodeDetailed Seam550.idl bytes)
                                  "a declared document reads alike under both readings"

                              v, d, bytes)

              // Every derived tag is on the wire, and no case name is.
              let all = rows |> List.map (fun (_, _, b) -> b) |> String.concat "\n"

              for tag in [ "buildTime"; "server"; "clientIsland"; "pending"; "ready"; "failed" ] do
                  Expect.stringContains all ("\"" + tag + "\"") (sprintf "the draws reach the wire tag %s" tag)

              Expect.isFalse (all.Contains "\"ClientIsland\"") "a case name never reaches the wire"

              match tsLeg Seam550.idl rows with
              | None -> ()
              | Some results ->
                  rows
                  |> List.iteri (fun i (_, _, bytes) ->
                      match results.TryFind i with
                      | None -> failtestf "#%d: the TypeScript host answered nothing" i
                      | Some r ->
                          Expect.equal r.Authored bytes (sprintf "#%d TypeScript writes the interpreter's bytes" i)

                          match r.Decoded with
                          | Error m -> failtestf "#%d TypeScript refused %s: %s" i bytes m
                          | Ok(again, eq) ->
                              Expect.equal again bytes (sprintf "#%d TypeScript re-encodes the bytes" i)
                              Expect.isTrue eq (sprintf "#%d TypeScript decodes the interpreter's value%s" i r.Shown)))

          testCase
              "the codec-only module reads and writes every case as the interpreter does, over host types"
              (fun _ ->
                  let rows =
                      (Seam550.accepted |> List.map (fun (r, d) -> r, d, d)) @ Seam550.undeclared

                  match Seam550.fsharpLeg (rows |> List.map (fun (r, d, _) -> r, d)) with
                  | None -> ()
                  | Some answers ->
                      List.zip rows answers
                      |> List.iter (fun ((root, doc, written), (fsFirst, fsStrict)) ->
                          let interpFirst, interpStrict = Seam550.interpreterLeg (root, doc) written
                          Expect.equal fsFirst interpFirst (sprintf "%s %s: the F# host's lenient read" root doc)
                          Expect.equal fsStrict interpStrict (sprintf "%s %s: the F# host's strict read" root doc))

                      for (root, doc), (first, strict) in
                          List.zip Seam550.accepted (List.truncate Seam550.accepted.Length answers) do
                          Expect.equal
                              first
                              (Canonical.write Rendering.CrossHost (Result.defaultWith failwith (Json.parse doc)))
                              (sprintf "%s: byte-identical" doc)

                          Expect.equal
                              strict
                              "ok"
                              (sprintf "%s %s: the strict reading accepts a declared document" root doc)

                      for (_, doc, _), (first, strict) in
                          List.zip Seam550.undeclared (List.skip Seam550.accepted.Length answers) do
                          Expect.isFalse
                              (first.StartsWith "UndeclaredMember")
                              (sprintf "%s: the lenient reading reads past it" doc)

                          Expect.stringStarts
                              strict
                              "UndeclaredMember at $["
                              (sprintf "%s: the strict reading refuses it at the member" doc))

          testCase "a typed host codec keeps its code and its path, under the slot and under the case" (fun _ ->
              let refused =
                  [ "Fault", "{\"$type\":\"emptySpace\",\"addr\":\"a\",\"space\":{\"lo\":\"x\"}}"
                    "Predicate", "{\"$type\":\"equalTo\",\"column\":\"c\",\"type\":\"int\",\"value\":\"x\"}" ]

              match Seam550.fsharpLeg refused with
              | None -> ()
              | Some answers ->
                  let first = answers |> List.map fst
                  // At the slot: the host decoder's WrongKind at `lo`, under `space` — not OutOfRange at the slot.
                  Expect.stringStarts
                      first[0]
                      "WrongKind at $[\"space\"][\"lo\"]"
                      "the slot codec's refusal, under the slot"
                  // At the case: the dependent read's OutOfRange at `value`, where query pins it.
                  Expect.stringStarts first[1] "OutOfRange at $[\"value\"]" "the case codec's refusal, under the case")

          testCase "each new declaration refusal is red on a planted violation" (fun _ ->
              let refusedWith (fragment: string) (idl: Idl) =
                  let faults = Declare.errors idl |> List.map VocabularyFault.describe

                  Expect.exists faults (fun f -> f.Contains fragment) (sprintf "refused: %s (got %A)" fragment faults)

              let collide =
                  { Seam550.placement with
                      Cases =
                          Seam550.placement.Cases
                          @ [ { Seam550.placement.Cases[0] with
                                  Tag = "buildTime" } ] }

              refusedWith
                  "derives the wire tag 'buildTime'"
                  { Seam550.idl with
                      Unions = collide :: Seam550.idl.Unions.Tail }

              // The control: the same two names under the case-name rule carry two tags.
              Expect.isEmpty
                  (Declare.errors
                      { Seam550.idl with
                          Unions =
                              { collide with
                                  TagRule = UnionTagRule.CaseName }
                              :: Seam550.idl.Unions.Tail })
                  "under the case-name rule the two cases are told apart"

              let withCase (h: HostedCodec) =
                  let p = Seam550.predicate

                  { Seam550.idl with
                      Unions =
                          Seam550.idl.Unions
                          |> List.map (fun u ->
                              if u.Name = p.Name then
                                  { p with
                                      Cases = { p.Cases[0] with Hosted = Some h } :: p.Cases.Tail }
                              else
                                  u) }

              let h = Seam550.typed "string * Host.Cell" "Host.encCompared" "Host.decEqualTo"
              refusedWith "declares no wire form" (withCase { h with Wire = Some TStr })

              let transparent =
                  { Seam550.idl with
                      Harden =
                          { HardenPolicy.Undeclared with
                              TransparentUnions = [ "Predicate", "EqualTo" ] } }

              refusedWith "has no members for a case-level host codec" transparent)

          testCase
              "the structural module declares the host payload of a case codec and agrees with the interpreter"
              (fun _ ->
                  let moduleText =
                      match Gen.fsharpModule "Seam550Structural" (checkedOf Seam550.idl) [ "Holder"; "Seams" ] with
                      | Ok m -> m
                      | Error e -> failtestf "the structural module was refused: %s" (CodegenError.describe e)

                  Expect.stringContains
                      moduleText
                      "| EqualTo of string * Host.Cell"
                      "the case declares the codec's payload"

                  let docs =
                      [ for f in Seam550.accepted |> List.filter (fun (r, _) -> r = "Fault") |> List.map snd do
                            for p in Seam550.accepted |> List.filter (fun (r, _) -> r = "Predicate") |> List.map snd do
                                sprintf
                                    "{\"id\":\"n\",\"kind\":{\"$type\":\"Seams\",\"fault\":%s,\"predicate\":%s}}"
                                    f
                                    p ]

                  let dll (name: string) =
                      "#r @\"" + Path.Combine(AppContext.BaseDirectory, name) + "\"\n"

                  let script =
                      dll "Fuaran.Core.Text.dll"
                      + dll "Fuaran.Core.Wire.dll"
                      + dll "Fuaran.Core.Tree.dll"
                      + dll "Fuaran.Core.Validator.dll"
                      + "open Fuaran.Core\n"
                      + Seam550.hostSource
                      + "\n"
                      + moduleText.Replace("module Seam550Structural\n", "")
                      + "\n\n"
                      + (docs
                         |> List.map (fun d ->
                             sprintf
                                 "printfn \"%%s\" (match decodeNode %s with Ok n -> encodeNode n | Error e -> DecodeError.render e)"
                                 (Canonical.write Rendering.CrossHost (JStr d)))
                         |> String.concat "\n")
                      + "\n"

                  let path =
                      Path.Combine(Path.GetTempPath(), sprintf "fuaran-550s-%s.fsx" (Guid.NewGuid().ToString "N"))

                  File.WriteAllText(path, script)

                  try
                      match ChildProcess.run (ChildProcess.command "dotnet" ("fsi \"" + path + "\"")) with
                      | Error _ -> ()
                      | Ok p ->
                          Expect.equal p.Exit 0 (sprintf "the structural module runs: %s" p.Stderr)

                          let lines =
                              p.Stdout.Replace("\r\n", "\n").Split('\n') |> Array.filter (fun l -> l <> "")

                          for d, line in List.zip docs (List.ofArray lines) do
                              let interpreter =
                                  Decode.decode Seam550.idl d |> Result.bind (Encode.encode Seam550.idl)

                              Expect.equal
                                  (Ok line)
                                  interpreter
                                  (sprintf "%s: the F# host's bytes are the interpreter's" d)
                  finally
                      try
                          File.Delete path
                      with _ ->
                          ())

          testCase "a tag-rule change is a wire break, a case-codec change undecided" (fun _ ->
              let before = Seam550.idl

              let after =
                  { before with
                      Unions =
                          before.Unions
                          |> List.map (fun u ->
                              if u.Name = "Placement" then
                                  { u with
                                      TagRule = UnionTagRule.CaseName }
                              elif u.Name = "Predicate" then
                                  { u with
                                      Cases = u.Cases |> List.map (fun c -> { c with Hosted = None }) }
                              else
                                  u) }

              match Diff.ofValues (before, None) (after, None) with
              | Error m -> failtestf "%s" m
              | Ok v ->
                  let rows = v.Changes |> List.map (fun c -> c.Change, c.Severity)

                  Expect.contains
                      rows
                      (UnionTagRuleChanged("Placement", "lowerFirst", "caseName"), Severity.BreakingWire)
                      "a rule change re-tags every case"

                  Expect.exists
                      rows
                      (fun (c, s) ->
                          match c with
                          | UnionCaseHostedChanged("Predicate", "EqualTo", _, "") -> s = Severity.Unclassifiable
                          | _ -> false)
                      "a case codec retired is undecided") ]

// ---------------------------------------------------------------------------
// Revision 745 (DECISIONS.md D305) — a presence-keyed case's synthesised member is read at its declared
// type and compared with the declared value in value space, by the interpreter and by the generated
// F# and TypeScript readers alike. Two vocabularies: the canonical-form law set's, over its
// `synthesised` vectors, and one whose synthesised record holds numbers, which the F* model cannot
// state, so these three hosts are the only witnesses of its spellings: a float in another layout
// reads as the declared value, and an int member written `3.0` or `3e0` is refused where it fails to
// decode (ruling D305.2), not admitted as the bytes `3`.
// ---------------------------------------------------------------------------

module private Synthesised745 =

    let private field (name: string) (t: IdlType) : IdlField =
        { Name = name
          Type = t
          Opt = Optional
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = Annotations.Empty }

    /// `Link.target` picks `ByUrl` by its key `url`, which synthesises `sp` at `{c:3,k:Critical,t:"x",w:2.5}`.
    let numbers: Idl =
        { CanonicalFormVectorExport.idl with
            Kinds =
                [ { Tag = "Link"
                    Category = "Display"
                    Fields = [ field "target" (TUnion("Target", [])) ]
                    Annotations = Annotations.Empty } ]
            Unions =
                [ { Name = "Target"
                    Params = []
                    Cases =
                      [ { Tag = "ByUrl"
                          Fields = [ { field "url" TStr with Opt = Required } ]
                          Annotations = Annotations.Empty
                          Hosted = None }
                        { Tag = "ByRef"
                          Fields = [ { field "ref" TStr with Opt = Required }; field "sp" (TRecord("Spot", [])) ]
                          Annotations = Annotations.Empty
                          Hosted = None } ]
                    Annotations = Annotations.Empty
                    TagRule = UnionTagRule.CaseName
                    Discrimination =
                      UnionDiscrimination.ByPresence
                          [ { Case = "ByUrl"
                              Key = "url"
                              Synthesised =
                                [ "sp", VRecord [ "c", VInt 3; "k", VEnum "Critical"; "t", VStr "x"; "w", VFloat 2.5 ] ] }
                            { Case = "ByRef"
                              Key = "ref"
                              Synthesised = [] } ] } ]
            Records =
                [ { Name = "Spot"
                    Params = []
                    Fields = [ field "c" TInt; field "k" (TEnum "Tone"); field "t" TStr; field "w" TFloat ]
                    Annotations = Annotations.Empty
                    Inline = false } ] }

    let private link (sp: string) =
        """{"id":"n","kind":{"$type":"Link","sp":""" + sp + ""","url":"u"}}"""

    /// Each spelling of the synthesised member, and its outcome on every host: `ok` and the canonical
    /// bytes, or the refusal's code and path.
    let numberRows: (string * string) list =
        let read = "ok " + link """{"c":3,"k":"Critical","t":"x","w":2.5}"""

        [ link """{"c":3,"k":"Critical","t":"x","w":2.5}""", read
          link """{"c":3,"k":"Critical","t":"x","w":2.50}""", read
          link """{"c":3,"k":"Critical","t":"x","w":25e-1}""", read
          link """{"w":2.5,"t":"x","k":"Danger","c":3}""", read
          link """{"c":3.0,"k":"Critical","t":"x","w":2.5}""", """WrongKind ["kind","sp","c"]"""
          link """{"c":3e0,"k":"Critical","t":"x","w":2.5}""", """WrongKind ["kind","sp","c"]"""
          link """{"c":4,"k":"Critical","t":"x","w":2.5}""", """OutOfRange ["kind","sp"]""" ]

    /// The interpreter's outcome, in the line every leg prints.
    let interpreter (idl: Idl) (doc: string) : string =
        match Decode.decodeDetailed idl doc with
        | Ok v ->
            match Encode.encode idl v with
            | Ok b -> "ok " + b
            | Error m -> failtestf "the interpreter did not re-encode %s: %s" doc m
        | Error e ->
            DecodeError.codeName e.Code
            + " "
            + Canonical.write Rendering.CrossHost (DecodePath.toJson e.Path)

    let private kinds (idl: Idl) = idl.Kinds |> List.map _.Tag

    /// The generated F# module under `dotnet fsi`, a line per document; `None` without `dotnet`.
    let fsharpLeg (idl: Idl) (docs: string list) : string list option =
        let moduleText =
            match Gen.fsharpModule "Synthesised745" (checkedOf idl) (kinds idl) with
            | Ok m -> m
            | Error e -> failtestf "the F# backend refused: %s" (CodegenError.describe e)

        let dll (name: string) =
            "#r @\"" + Path.Combine(AppContext.BaseDirectory, name) + "\"\n"

        let script =
            ([ "Fuaran.Core.Text.dll"
               "Fuaran.Core.Wire.dll"
               "Fuaran.Core.Tree.dll"
               "Fuaran.Core.Validator.dll" ]
             |> List.map dll
             |> String.concat "")
            + moduleText.Replace("module Synthesised745\n", "")
            + "\n\nlet show (doc: string) =\n"
            + "    match decodeNode doc with\n"
            + "    | Ok n -> printfn \"ok %s\" (encodeNode n)\n"
            + "    | Error e -> printfn \"%s %s\" (DecodeError.codeName e.Code) (Canonical.write Rendering.CrossHost (DecodePath.toJson e.Path))\n\n"
            + (docs |> List.map (fun d -> "show " + SourceLit.fsString d) |> String.concat "\n")
            + "\n"

        let path =
            Path.Combine(Path.GetTempPath(), sprintf "fuaran-745-%s.fsx" (Guid.NewGuid().ToString "N"))

        File.WriteAllText(path, script)

        try
            match ChildProcess.run (ChildProcess.command "dotnet" ("fsi \"" + path + "\"")) with
            | Error _ -> None
            | Ok p when p.Exit <> 0 -> failtestf "the generated module did not run: %s\n%s" p.Stderr p.Stdout
            | Ok p ->
                p.Stdout.Replace("\r\n", "\n").Split('\n')
                |> Array.filter (fun l -> l <> "")
                |> List.ofArray
                |> Some
        finally
            try
                File.Delete path
            with _ ->
                ()

    /// The generated TypeScript codec under node, a line per document; `None` without `node`.
    let typescriptLeg (idl: Idl) (docs: string list) : string list option =
        let moduleText =
            match Gen.typescriptModule (checkedOf idl) (kinds idl) with
            | Ok m -> m
            | Error e -> failtestf "the TypeScript backend refused: %s" (CodegenError.describe e)

        let harness =
            moduleText
            + "\nconst __docs = [\n"
            + (docs
               |> List.map (fun d -> "  " + Canonical.write Rendering.CrossHost (JStr d) + ",")
               |> String.concat "\n")
            + "\n];\n"
            + "for (const d of __docs) { const r = decodeNode(d); console.log(r.ok ? 'ok ' + encodeNode(r.value) : r.error.code + ' ' + JSON.stringify(r.error.path)); }\n"

        runNode harness
        |> Option.map (fun out ->
            out.Replace("\r\n", "\n").Split('\n')
            |> Array.filter (fun l -> l <> "")
            |> List.ofArray)

    /// The law set's `synthesised` vectors, admitted and refused, as node documents.
    let lawDocuments () : string list =
        CanonicalFormVectorExport.inputs @ CanonicalFormVectorExport.refusalInputs
        |> List.filter (fun (_, law, _) -> law = "synthesised")
        |> List.map (fun (_, _, body) -> CanonicalFormVectorExport.document body)

[<Tests>]
let synthesisedInValueSpace =
    testList
        "Revision 745 — a synthesised member is read in value space, alike on the three hosts"
        [ testCase "the interpreter reads each numeric spelling as pinned, and refuses an int written as a float"
          <| fun _ ->
              for doc, want in Synthesised745.numberRows do
                  Expect.equal (Synthesised745.interpreter Synthesised745.numbers doc) want doc

          testCase "the F* model does not state the numeric vocabulary, so these hosts are its only witnesses"
          <| fun _ ->
              match FStarTarget.vocabularyModule "M" (checkedOf Synthesised745.numbers) [ "Link" ] with
              | Ok _ -> failtest "the F* target modelled a synthesised value holding a number"
              | Error e -> Expect.stringContains (CodegenError.describe e) "holds a number" "refused by name"

          for name, idl, rows in
              [ "the numeric vocabulary", Synthesised745.numbers, (fun () -> Synthesised745.numberRows |> List.map fst)
                "the law set's synthesised vectors", CanonicalFormVectorExport.idl, Synthesised745.lawDocuments ] do
              testCase (sprintf "%s: the generated F# and TypeScript readers answer what the interpreter answers" name)
              <| fun _ ->
                  let docs = rows ()
                  Expect.isNonEmpty docs "there are documents to read"
                  let reference = docs |> List.map (Synthesised745.interpreter idl)

                  match Synthesised745.fsharpLeg idl docs with
                  | None -> skiptest "dotnet not on PATH - the generated F# leg cannot run"
                  | Some lines -> Expect.equal lines reference "the generated F# reader, line for line"

                  match Synthesised745.typescriptLeg idl docs with
                  | None -> skiptest noNode
                  | Some lines -> Expect.equal lines reference "the generated TypeScript reader, line for line" ]
