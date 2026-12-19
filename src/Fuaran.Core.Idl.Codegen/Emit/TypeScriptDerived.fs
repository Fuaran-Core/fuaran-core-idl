namespace Fuaran.Core.Idl.Emit

open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types
open Fuaran.Core.Idl.Emit.Core
open Fuaran.Core.Idl.Emit.Annotations
open Fuaran.Core.Idl.Emit.FSharpDefaults

/// The TypeScript backend's structural derivations, collecting decoders and their declarations
/// (Phases 380, 381; `TypeScript` until the Revision 388 split along its banners).
module internal TypeScriptDerived =
    open TypeScriptCodec
    open TypeScriptDeclarations

    // -----------------------------------------------------------------------
    // Revision 380 — the STRUCTURAL DERIVATIONS (Revision 374) and the COLLECTING DECODERS (Revision 377)
    // in the TypeScript host. Every derivation is opt-in exactly as on the F# side, and is stated
    // over the SAME analysis rather than a second one: which positions are structural children
    // (`Derive.structural`), which declarations hold a node (`Decl.NodeHolders`),
    // which fields a fold descends (`Decl.foldReach`), when a defect is a leaf's
    // (`SlotTraversal.collectsOver`). Revision 524 — the plans and walks are `Derive`'s, one per
    // derivation, and this file prints them. ADMISSIBILITY IS THE F# PATH'S: the requests are run through
    // the F# derivation first and its refusal is this path's refusal, so the two hosts accept and
    // refuse the same requests with the same typed error.
    //
    // This host holds a value in its WIRE shape — plain objects keyed by wire field name, a union
    // case tagged by the discriminator, an enum as its wire string, an absent optional as
    // `undefined`, a map as an object — so every derived member reads and rebuilds that shape. A
    // map is walked in Ordinal key order, the order the F# host's `Map` iterates in, so the two
    // hosts list the nodes a map holds, and fold over its values, in the same order.
    //
    // `MapMsg` has no TypeScript counterpart: this host holds a handler slot (`TFn`) as its
    // sentinel's `null` and declares no message type, so a message map has nothing to rewrite. The
    // request is still checked — a vocabulary the F# path refuses is refused here — and emits
    // nothing.
    // -----------------------------------------------------------------------

    /// `obj.name`, or `obj["odd name"]` for a key JavaScript cannot spell bare.
    let private tsProp (obj: string) (name: string) = tsDiscProp name obj

    /// `[...a, ...b]`, a single operand as itself, or `[]`.
    let private tsAppend (xs: string list) =
        match xs with
        | [] -> "[]"
        | [ x ] -> x
        | _ -> "[" + (xs |> List.map (fun x -> "..." + x) |> String.concat ", ") + "]"

    /// The kind object of the node bound to `n` — the node itself under the flat envelope.
    let private tsKindOf (flat: bool) (n: string) = if flat then n else n + ".kind"

    /// The `switch` over the kind tag of `k` — one arm per entry, then `fallback`.
    let private tsKindSwitch (disc: string) (indent: string) (arms: (string * string) list) (fallback: string) =
        [ yield indent + "switch (" + tsDiscProp disc "k" + ") {"
          for tag, body in arms do
              yield indent + "  case " + SourceLit.tsString tag + ": " + body
          yield indent + "  default: " + fallback
          yield indent + "}" ]
        |> String.concat "\n"

    // -----------------------------------------------------------------------
    // Revision 722 (DECISIONS.md D285) — a derived member over an INLINE declaration. This host holds
    // the wire shape, where the declaration's members are its holder's own keys, and a holder's
    // type is its own members intersected with the declaration's (D283.1): the holder is a value of
    // the declaration's member type. So a derived member reads the declaration off its holder, and
    // where it answers the declaration's value it answers the declaration's own members rebuilt
    // alone (`valMembers<Name>(holder)`), which is what the F# host's value of the type holds.
    // -----------------------------------------------------------------------

    /// The expression a union's case is switched on over the value bound to `v`, and a case's
    /// label under it: a tagged union's discriminator and wire tag; a presence-keyed union's case
    /// as `ePick` reads it from the keys `v` carries, by index.
    let private tsCaseOf (disc: string) (u: IdlUnion) : string * (IdlUnionCase -> string) =
        match u.Discrimination with
        | UnionDiscrimination.Tagged -> tsDiscProp disc "v", (fun c -> SourceLit.tsString (u.WireTagOf c.Tag))
        | UnionDiscrimination.ByPresence keyed ->
            "ePick(v, " + tsPickRules keyed + ")",
            (fun c ->
                keyed
                |> List.tryFindIndex (fun k -> k.Case = c.Tag)
                |> Option.defaultValue -1
                |> string)

    /// The value of the inline declaration `slot`, read off the holder bound to `recv`.
    let private tsInlineValue (slot: InlineSlot) (recv: string) : string =
        "valMembers" + tsInlineName slot + "(" + recv + ")"

    /// The helper every `valMembers<Name>` rebuilds through.
    let private tsHeldMembersHelper: string =
        [ "// Revision 722 — the value of an inline declaration: its own members, read off the object holding"
          "// it and rebuilt alone. A presence-keyed union's is the picked case's (`undefined` for no case)."
          "const heldMembers = (h, keys) => {"
          "  const o = {};"
          "  for (const k of keys) { if (h[k] !== undefined) o[k] = h[k]; }"
          "  return o;"
          "};" ]
        |> String.concat "\n"

    /// `valMembers<Name>(h)` for one inline declaration: an inline record's members, or the
    /// members of the case a presence-keyed union's holder carries. A member a case SYNTHESISES is
    /// the codec's (D283.3) and is no part of the value.
    let private tsInlineValueDecl (slot: InlineSlot) : string =
        let keys (fs: IdlField list) =
            "["
            + (fs |> List.map (fun f -> SourceLit.tsString f.Name) |> String.concat ", ")
            + "]"

        match slot with
        | InlineSlot.Record r ->
            sprintf "function valMembers%s(h) {\n  return heldMembers(h, %s);\n}" r.Decl.Name (keys r.Fields)
        | InlineSlot.Keyed(u, keyed) ->
            let arms =
                keyed
                |> List.mapi (fun i k ->
                    let fs =
                        u.Cases
                        |> List.tryFind (fun c -> c.Tag = k.Case)
                        |> Option.map _.Fields
                        |> Option.defaultValue []

                    sprintf "    case %d: return heldMembers(h, %s);" i (keys fs))

            sprintf "function valMembers%s(h) {\n  switch (ePick(h, %s)) {\n" u.Name (tsPickRules keyed)
            + String.concat "\n" (arms @ [ "    default: return undefined;" ])
            + "\n  }\n}"

    /// The inline declarations whose value a requested slot enumerator, fold or projection reads
    /// off a holder, in declaration order (records, then unions).
    let private tsInlineValuesRead (ctx: Decl) (requests: Derivation list) : InlineSlot list =
        let idl = ctx.Idl

        let held (fs: IdlField list) (reads: IdlField -> bool) =
            fs |> List.filter reads |> List.choose (tsInlineOf idl)

        let read =
            requests
            |> List.collect (fun r ->
                match r with
                | Derivation.SlotsOf t ->
                    held ((ctx.Kinds |> List.collect _.Fields) @ idl.NodeFields) (fun f ->
                        (Derive.slotPosition t f).IsSome)
                | Derivation.Fold n ->
                    Decl.tryUnion ctx n
                    |> Option.filter Decl.isKeyed
                    |> Option.bind (fun u -> Decl.inlineSlot idl (TUnion(u.Name, u.Params |> List.map TVar)))
                    |> Option.toList
                | Derivation.Projections(n, fields) ->
                    Decl.tryUnion ctx n
                    |> Option.map (fun u ->
                        held (u.Cases |> List.collect _.Fields) (fun f -> List.contains f.Name fields))
                    |> Option.defaultValue []
                | _ -> [])
            |> List.map tsInlineName
            |> Set.ofList

        (ctx.Records |> List.map (fun r -> TRecord(r.Name, [])))
        @ (ctx.Unions |> List.map (fun u -> TUnion(u.Name, u.Params |> List.map TVar)))
        |> List.choose (Decl.inlineSlot idl)
        |> List.filter (fun slot -> read.Contains(tsInlineName slot))

    /// Emission 1 — public `wireTag`, `allWireTags`, `children`, `withChildren` (kids first, so
    /// `withChildren(children(n), n)` is `n` rebuilt), and `nodeWitness` over them: the four members
    /// of Core's `NodeWitness`, as a plain object, since this host has no Core runtime to type it.
    let private tsStructuralDecl
        (disc: string)
        (flat: bool)
        (kinds: IdlKind list)
        : Result<string * string list, CodegenError> =
        let bearing =
            kinds
            |> List.choose (fun k ->
                match Derive.structuralFields k.Fields with
                | [] -> None
                | fs -> Some(k, fs))

        let rebuild (assigns: string) =
            if flat then
                sprintf "{ ...n, %s }" assigns
            else
                sprintf "{ ...n, kind: { ...k, %s } }" assigns

        let childArms =
            bearing
            |> List.map (fun (k, fs) ->
                let items =
                    fs
                    |> List.map (fun (f, isList) -> (if isList then "..." else "") + tsProp "k" f.Name)
                    |> String.concat ", "

                k.Tag, sprintf "return [%s];" items)

        let replaceArms =
            bearing
            |> List.map (fun (k, fs) ->
                Derive.childLayout k.Tag fs
                |> Result.map (fun layout ->
                    let assigns =
                        match layout with
                        | ChildLayout.Whole f -> SourceLit.tsKey f.Name + ": kids"
                        | ChildLayout.Positional fs ->
                            fs
                            |> List.mapi (fun i f -> sprintf "%s: kids[%d]" (SourceLit.tsKey f.Name) i)
                            |> String.concat ", "

                    k.Tag, sprintf "return %s;" (rebuild assigns)))
            |> sequenceR

        let allTags =
            "const allWireTags = ["
            + (kinds |> List.map (fun k -> SourceLit.tsString k.Tag) |> String.concat ", ")
            + "];"

        replaceArms
        |> Result.map (fun replaceArms ->
            [ "// Revision 380 — STRUCTURAL ACCESS. The kind's wire tag — the discriminator it is encoded under."
              "function wireTag(n) {"
              "  return " + tsDiscProp disc (tsKindOf flat "n") + ";"
              "}"
              ""
              "// Every wire tag this module's kinds are encoded under, in declaration order."
              allTags
              ""
              "// The node's ordered structural children, in field order: a node or node list a kind always"
              "// carries. An optional node is a keyed position, not a child."
              "function children(n) {"
              "  const k = " + tsKindOf flat "n" + ";"
              tsKindSwitch disc "  " childArms "return [];"
              "}"
              ""
              "// The node with exactly this structural child list, its id and kind kept."
              "function withChildren(kids, n) {"
              "  const k = " + tsKindOf flat "n" + ";"
              tsKindSwitch disc "  " replaceArms "return n;"
              "}"
              ""
              "// The structural witness — Core's `NodeWitness` members over this module's node."
              "const nodeWitness = {"
              "  id: (n) => n.id,"
              "  kindTag: wireTag,"
              "  children: children,"
              "  replaceChildren: (n, kids) => withChildren(kids, n),"
              "};" ]
            |> String.concat "\n",
            [ "wireTag"; "allWireTags"; "children"; "withChildren"; "nodeWitness" ])

    /// The TypeScript lister of the nodes a value holds, in declaration order; a map in Ordinal key
    /// order, the order the F# host's `Map` iterates in.
    let private tsLister: PositionPrinter =
        { Node = sprintf "[%s]"
          List = fun e x b -> sprintf "%s.flatMap((%s) => %s)" e x b
          MapItem = fun e x -> sprintf "%s[%s]" e x
          Map = fun e x b _ -> sprintf "Object.keys(%s).sort().flatMap((%s) => %s)" e x b
          Named = sprintf "nodesIn%s(%s)"
          Other = fun _ -> "[]"
          OptionalVar = id
          Optional = fun e b -> sprintf "(%s === undefined ? [] : %s)" e b }

    /// The TypeScript rebuilder of a value with `f` applied to every node it holds.
    let private tsMapper: PositionPrinter =
        { Node = sprintf "f(%s)"
          List = fun e x b -> sprintf "%s.map((%s) => %s)" e x b
          MapItem = fun _ x -> x
          Map = fun e x b _ -> sprintf "keyedMapEntries(%s, (%s) => %s)" e x b
          Named = sprintf "mapNodesIn%s(f, %s)"
          Other = id
          OptionalVar = id
          Optional = fun e b -> sprintf "(%s === undefined ? undefined : %s)" e b }

    /// Emission 2 — the keyed walk: per-declaration node listers and rebuilders, the node-level
    /// `keyedChildren` / `withKeyedChildren` (arity-preserving), the full walk, and `keyedWitness`
    /// (Core's `KeyedWitness` members). Every node position that is not a structural child: an
    /// optional node, a node in a record, a union case, a list or a map, and the node envelope.
    let private tsKeyedDecl (disc: string) (flat: bool) (ctx: Decl) : Result<string * string list, CodegenError> =
        let hs = ctx.NodeHolders
        let collectField (f: IdlField) e = Derive.positionsOf tsLister hs f e
        let mapField (f: IdlField) e = Derive.positionsOf tsMapper hs f e

        // Revision 722 — this host holds the wire shape, so a member holding an inline declaration is
        // read from its holder ([[tsMemberAt]]) and its rebuilt members are SPREAD into the
        // holder's; an inline declaration's mapper therefore answers the rebuilt members alone,
        // never a copy of the holder, which a second inline member's spread would overwrite.
        let at = tsMemberAt ctx.Idl

        // The holder is always there, so an inline member is walked as a required one: an optional
        // presence-keyed union with no case present answers no node from its own functions.
        let held (f: IdlField) : IdlField =
            match tsInlineOf ctx.Idl f with
            | Some _ -> { f with Opt = Required }
            | None -> f

        /// `const __m<i> = …;` per field, then the object of the rebuilt members.
        let rebuilt (indent: string) (fs: IdlField list) (access: IdlField -> string) =
            fs
            |> List.mapi (fun i f -> mapField (held f) (access f) |> Result.map (fun b -> i, f, b))
            |> sequenceR
            |> Result.map (fun xs ->
                let lets =
                    xs
                    |> List.map (fun (i, _, b) -> sprintf "%sconst __m%d = %s;\n" indent i b)
                    |> String.concat ""

                let assigns =
                    xs
                    |> List.map (fun (i, f, _) ->
                        match tsInlineOf ctx.Idl f with
                        | Some _ -> sprintf "...__m%d" i
                        | None -> sprintf "%s: __m%d" (SourceLit.tsKey f.Name) i)
                    |> String.concat ", "

                lets, assigns)

        let listed (access: IdlField -> string) (fs: IdlField list) =
            fs
            |> List.map (fun f -> collectField (held f) (access f))
            |> sequenceR
            |> Result.map tsAppend

        let recordHelpers (r: IdlRecord, fs: IdlField list) =
            // An inline record's `v` is its holder: the rebuilt members alone (see [[at]]).
            let whole = if r.Inline then "" else "...v, "

            match listed (at "v") fs, rebuilt "  " fs (at "v") with
            | Error e, _
            | _, Error e -> Error e
            | Ok items, Ok(lets, assigns) ->
                Ok
                    [ sprintf "function nodesIn%s(v) {\n  return %s;\n}" r.Name items
                      sprintf "function mapNodesIn%s(f, v) {\n%s  return { %s%s };\n}" r.Name lets whole assigns ]

        let unionHelpers (u: IdlUnion, holding: (IdlUnionCase * (int * IdlField) list) list, _: bool) =
            // A tagged union's case is its discriminator; a presence-keyed union's `v` is its holder,
            // its case the one `ePick` reads from the holder's keys, by index, and its mapper answers
            // the rebuilt members alone.
            let tag, caseLit = tsCaseOf ctx.Idl.Wire.Discriminator u
            let whole, unmapped = if Decl.isKeyed u then "", "{}" else "...v, ", "v"

            let listerArms =
                holding
                |> List.map (fun (c, fs) ->
                    listed (at "v") (List.map snd fs)
                    |> Result.map (sprintf "    case %s: return %s;" (caseLit c)))
                |> sequenceR

            let mapperArms =
                holding
                |> List.map (fun (c, fs) ->
                    rebuilt "      " (List.map snd fs) (at "v")
                    |> Result.map (fun (lets, assigns) ->
                        sprintf "    case %s: {\n%s      return { %s%s };\n    }" (caseLit c) lets whole assigns))
                |> sequenceR

            match listerArms, mapperArms with
            | Error e, _
            | _, Error e -> Error e
            | Ok listerArms, Ok mapperArms ->
                Ok
                    [ sprintf "function nodesIn%s(v) {\n  switch (%s) {\n" u.Name tag
                      + String.concat "\n" (listerArms @ [ "    default: return [];" ])
                      + "\n  }\n}"
                      sprintf "function mapNodesIn%s(f, v) {\n  switch (%s) {\n" u.Name tag
                      + String.concat "\n" (mapperArms @ [ sprintf "    default: return %s;" unmapped ])
                      + "\n  }\n}" ]

        // This host holds the WIRE shape, so a kind's keyed positions are its wire fields.
        Derive.keyedPlan ctx (fun k -> Ok k.Fields)
        |> Result.bind (fun plan ->
            let helpers =
                (plan.Records |> List.map recordHelpers)
                @ (plan.Unions |> List.map unionHelpers)
                |> sequenceR
                |> Result.map List.concat

            let listerArms =
                plan.Kinds
                |> List.map (fun (k, fs) ->
                    listed (at "k") fs
                    |> Result.map (fun items -> k.Tag, sprintf "ofKind = %s; break;" items))
                |> sequenceR

            let envListers =
                plan.Envelope
                |> List.map (fun f -> collectField f (tsProp "n" f.Name))
                |> sequenceR

            let mapperArms =
                plan.Kinds
                |> List.map (fun (k, fs) ->
                    rebuilt "      " fs (at "k")
                    |> Result.map (fun (lets, assigns) ->
                        k.Tag, sprintf "{\n%s      kind = { %s };\n      break;\n    }" lets assigns))
                |> sequenceR

            let envMappers =
                plan.Envelope
                |> List.mapi (fun i f -> mapField f (tsProp "n" f.Name) |> Result.map (fun b -> i, f, b))
                |> sequenceR

            match helpers, listerArms, envListers, mapperArms, envMappers with
            | Error e, _, _, _, _
            | _, Error e, _, _, _
            | _, _, Error e, _, _
            | _, _, _, Error e, _
            | _, _, _, _, Error e -> Error e
            | Ok helpers, Ok listerArms, Ok envListers, Ok mapperArms, Ok envMappers ->
                let envLets =
                    envMappers
                    |> List.map (fun (i, _, b) -> sprintf "  const __e%d = %s;\n" i b)
                    |> String.concat ""

                let envAssigns =
                    envMappers
                    |> List.map (fun (i, f, _) -> sprintf ", %s: __e%d" (SourceLit.tsKey f.Name) i)
                    |> String.concat ""

                let mapKeyedReturn =
                    if flat then
                        sprintf "  return { ...n, ...kind%s };" envAssigns
                    else
                        sprintf "  return { ...n, kind: { ...k, ...kind }%s };" envAssigns

                let text =
                    [ yield
                          "// Revision 380 — KEYED POSITIONS. A map is rebuilt entry by entry in Ordinal key order — the\n// order `keyedChildren` lists its nodes in.\nconst keyedMapEntries = (m, f) => {\n  const out = Object.create(null);\n  for (const key of Object.keys(m).sort()) out[key] = f(m[key]);\n  return out;\n};"
                      yield! helpers
                      yield
                          [ "// The nodes this node holds in keyed, non-structural positions, in declaration order."
                            "function keyedChildren(n) {"
                            "  const k = " + tsKindOf flat "n" + ";"
                            "  let ofKind;"
                            tsKindSwitch disc "  " listerArms "ofKind = [];"
                            "  return " + tsAppend ("ofKind" :: envListers) + ";"
                            "}" ]
                          |> String.concat "\n"
                      yield
                          [ "function mapKeyed(f, n) {"
                            "  const k = " + tsKindOf flat "n" + ";"
                            "  let kind = {};"
                            tsKindSwitch disc "  " mapperArms "break;"
                            envLets + mapKeyedReturn
                            "}" ]
                          |> String.concat "\n"
                      yield
                          [ "// The node with these nodes in its keyed positions, position for position (arity-preserving)."
                            "function withKeyedChildren(kids, n) {"
                            "  let i = 0;"
                            "  return mapKeyed((old) => (i < kids.length ? kids[i++] : old), n);"
                            "}"
                            ""
                            "// The generated full walk: every node position the vocabulary declares, structural and keyed."
                            "function idsUniqueFullWalk(root) {"
                            "  const seen = new Set();"
                            "  const stack = [root];"
                            "  while (stack.length > 0) {"
                            "    const x = stack.pop();"
                            "    if (seen.has(x.id)) return false;"
                            "    seen.add(x.id);"
                            "    stack.push(...children(x), ...keyedChildren(x));"
                            "  }"
                            "  return true;"
                            "}"
                            ""
                            "// The keyed witness — Core's `KeyedWitness` members over this module's node."
                            "const keyedWitness = {"
                            "  surface: \"the generated full walk over every node position the vocabulary declares\","
                            "  keyedChildren: keyedChildren,"
                            "  replaceKeyedChildren: (n, kids) => withKeyedChildren(kids, n),"
                            "  placeKeyedChild: (n, id) => {"
                            "    const ks = keyedChildren(n);"
                            "    return ks.length === 0 ? undefined : withKeyedChildren([{ ...ks[0], id: id }, ...ks.slice(1)], n);"
                            "  },"
                            "  idsUnique: idsUniqueFullWalk,"
                            "};" ]
                          |> String.concat "\n" ]
                    |> String.concat "\n\n"

                Ok(text, [ "keyedChildren"; "withKeyedChildren"; "keyedWitness" ]))

    /// Emission 3 — `slotsOf<T>(n)`: every `[field name, value]` pair the node holds at the declared
    /// type `T` (directly, optional or in a list), kind fields first, then the envelope's.
    let private tsSlotsDecl (disc: string) (flat: bool) (ctx: Decl) (typeName: string) : string * string list =
        let ofField (owner: string) (f: IdlField) : string option =
            let e = tsProp owner f.Name
            let key = SourceLit.tsString f.Name

            Derive.slotPosition typeName f
            |> Option.map (fun at ->
                match tsInlineOf ctx.Idl f with
                // Revision 722 (D285) — an inline declaration's value is read off its holder, under the
                // name of the field that holds it; an optional presence-keyed union with no case
                // present is the absent slot.
                | Some slot when at.Optional ->
                    sprintf "((__v) => (__v === undefined ? [] : [[%s, __v]]))(%s)" key (tsInlineValue slot owner)
                | Some slot -> sprintf "[[%s, %s]]" key (tsInlineValue slot owner)
                | None ->
                    let direct =
                        if at.List then
                            sprintf "%s.map((__v) => [%s, __v])" e key
                        else
                            sprintf "[[%s, %s]]" key e

                    if at.Optional then
                        sprintf "(%s === undefined ? [] : %s)" e direct
                    else
                        direct)

        let arms =
            ctx.Kinds
            |> List.choose (fun k ->
                match k.Fields |> List.choose (ofField "k") with
                | [] -> None
                | xs -> Some(k.Tag, sprintf "ofKind = %s; break;" (tsAppend xs)))

        let env = ctx.Idl.NodeFields |> List.choose (ofField "n")
        let name = "slotsOf" + typeName

        [ sprintf
              "// Every [field name, value] pair this node holds at the declared type `%s`, kind fields first."
              typeName
          sprintf "function %s(n) {" name
          "  const k = " + tsKindOf flat "n" + ";"
          "  let ofKind;"
          tsKindSwitch disc "  " arms "ofKind = [];"
          "  return " + tsAppend ("ofKind" :: env) + ";"
          "}" ]
        |> String.concat "\n",
        [ name ]

    /// Emissions 5 and 6 — a union's fold and its field projections, the members of one object
    /// exported under the union's name (`Rule.fold`, `Trigger.owner`), as the F# host's `module`
    /// is. The object is declared as `<Union>$` and exported `as <Union>`, so a union named like a
    /// global the module reads (`Map`, `Object`, `Error`) shadows nothing inside the module.
    let private tsUnionModulesDecl
        (ctx: Decl)
        (requests: Derivation list)
        : Result<(IdlUnion * bool * string list * (string * string list)) list, CodegenError> =
        let idl = ctx.Idl
        let disc = idl.Wire.Discriminator

        let foldMember (u: IdlUnion) =
            let self = u.Name + "$"
            let tag, caseLit = tsCaseOf disc u

            // Revision 748 — the module-level function folding the record instantiation `t`.
            let recordFolder (t: IdlType) =
                sprintf "__fold$%s$%s" u.Name (Decl.instName t)

            let folder: FoldPrinter =
                { Self = fun st e -> sprintf "%s.fold(folder, %s, %s)" self st e
                  List = fun e x s b st -> sprintf "%s.reduce((%s, %s) => %s, %s)" e s x b st
                  MapItem = fun e x -> sprintf "%s[%s]" e x
                  Map = fun e x s b st -> sprintf "Object.keys(%s).sort().reduce((%s, %s) => %s, %s)" e s x b st
                  Record = fun st e t -> sprintf "%s(folder, %s, %s)" (recordFolder t) st e
                  // Revision 722 (D285) — a member holding an inline declaration is its holder.
                  Access = tsMemberAt idl
                  OptionalVar = fun e _ -> e
                  Optional = fun e _ b st -> sprintf "(%s === undefined ? %s : %s)" e st b
                  StepState = fun d _ _ -> sprintf "__c%d" d
                  Thread =
                    fun d st bodies ->
                        let c = sprintf "__c%d" d

                        sprintf
                            "(() => { let %s = %s; %sreturn %s; })()"
                            c
                            st
                            (bodies |> List.map (fun b -> sprintf "%s = %s; " c b) |> String.concat "")
                            c
                  Visit = sprintf "folder(%s, %s)"
                  // Revision 881 — the presence-keyed `u`'s members are its holder's at `e`: its case is
                  // the one `ePick` reads there, and a member omitted at its default is tested by the
                  // encoder's own predicate ([[tsIsDefault]]).
                  Keyed =
                    fun e _ c written body st ->
                        let at (m: IdlField) = e + "." + m.Name

                        let test (m: IdlField, isWritten) =
                            match m.Opt with
                            | OmitDefault d ->
                                tsIsDefault idl disc (at m) m.Type d
                                |> Result.map (fun p -> (if isWritten then "!(" else "(") + p + ")")
                            | _ -> Ok(at m + if isWritten then " !== undefined" else " === undefined")

                        match u.Discrimination with
                        | UnionDiscrimination.ByPresence keyed ->
                            written
                            |> List.map test
                            |> sequenceR
                            |> Result.map (fun tests ->
                                let picked = sprintf "ePick(%s, %s) === %s" e (tsPickRules keyed) (caseLit c)
                                let value = tsInlineValue (InlineSlot.Keyed(u, keyed)) e
                                sprintf "(%s ? %s : %s)" (String.concat " && " (picked :: tests)) (body at value) st)
                        | UnionDiscrimination.Tagged ->
                            Error(
                                CodegenError.UnsupportedConstruct(
                                    sprintf
                                        "a fold entering '%s' laid on its holder, which is not presence-keyed"
                                        u.Name,
                                    "a fold enters only a presence-keyed union laid on its holder (D312)",
                                    "fold the union where it is held"
                                )
                            ) }

            Derive.foldPlan ctx u
            |> Result.bind (fun (recursive, records) ->
                let arm (c, steps) =
                    Derive.foldSteps folder u steps (tsMemberAt idl "v") "state" 0
                    |> Result.map (sprintf "      case %s: return %s;" (caseLit c))

                // Revision 748 — each record instantiation holding the union is folded by its own
                // function, declared before the union's object and not exported.
                let record (t, steps) =
                    Derive.foldSteps folder u steps (tsMemberAt idl "v") "state" 0
                    |> Result.map (fun body ->
                        sprintf
                            "// Fold `folder` over every `%s` a `%s` holds, in preorder.\n"
                            u.Name
                            (Decl.instName t)
                        + sprintf "const %s = (folder, state, v) =>\n" (recordFolder t)
                        + sprintf "  %s;\n\n" body)

                List.map arm recursive
                |> sequenceR
                |> Result.bind (fun arms -> List.map record records |> sequenceR |> Result.map (fun rs -> arms, rs)))
            |> Result.map (fun (arms, records) ->

                // Revision 722 (D285) — a presence-keyed union's `v` is the object holding it: the folder
                // takes the union's own members, and a holder carrying no case folds nothing.
                let visit =
                    match Decl.inlineSlot idl (TUnion(u.Name, u.Params |> List.map TVar)) with
                    | Some slot ->
                        [ "    const __u = " + tsInlineValue slot "v" + ";"
                          "    if (__u === undefined) return state;"
                          "    state = folder(state, __u);" ]
                    | None -> [ "    state = folder(state, v);" ]

                [ sprintf "  // Fold `folder` over this value and every nested `%s` it holds, in preorder." u.Name
                  "  fold(folder, state, v) {" ]
                @ visit
                @ [ "    switch (" + tag + ") {" ]
                @ arms
                @ [ "      default: return state;"; "    }"; "  }," ]
                |> String.concat "\n",
                String.concat "" records)

        let projectionMember (u: IdlUnion) (field: string) =
            let tag, caseLit = tsCaseOf disc u

            Derive.projectionPlan u field
            |> Result.map (fun (carriers, total) ->
                [ yield
                      sprintf
                          "  // The `%s` field, %s."
                          field
                          (if total then
                               "which every case carries"
                           else
                               "where the case carries one (`undefined` where it does not)")
                  yield "  " + SourceLit.tsKey field + "(v) {"
                  yield "    switch (" + tag + ") {"
                  // Revision 722 (D285) — a field holding an inline declaration answers its value.
                  for c, _, f in carriers do
                      yield
                          sprintf
                              "      case %s: return %s;"
                              (caseLit c)
                              (match tsInlineOf idl f with
                               | Some slot -> tsInlineValue slot "v"
                               | None -> tsProp "v" field)
                  yield "      default: return undefined;"
                  yield "    }"
                  yield "  }," ]
                |> String.concat "\n")

        Derive.unionModules ctx requests
        |> Result.bind (fun unions ->
            unions
            |> List.map (fun (u, folds, fields) ->
                (if folds then foldMember u |> Result.map Some else Ok None)
                |> Result.bind (fun fold ->
                    fields
                    |> List.map (projectionMember u)
                    |> sequenceR
                    |> Result.map (fun projections ->
                        u,
                        folds,
                        fields,
                        ((fold |> Option.map snd |> Option.defaultValue "")
                         + sprintf "// Revision 380 — derived members of `%s`, exported as `%s`.\n" u.Name u.Name
                         + sprintf "const %s$ = {\n" u.Name
                         + String.concat "\n\n" ((fold |> Option.map fst |> Option.toList) @ projections)
                         + "\n};",
                         [ sprintf "%s$ as %s" u.Name u.Name ]))))
            |> sequenceR)

    /// Emission 7 — `default<Tag>Spec` / `default<Record>` for every kind and record whose every
    /// field has a value without the caller, in the shape the generated decoder produces: an
    /// omitted-at-default member filled as the decoder refills it, a declared default rendered as
    /// the scaffold renders it, an absent optional and a host-only member absent.
    let private tsDefaultRecordsDecl
        (idl: Idl)
        (disc: string)
        (ctx: Decl)
        : Result<string * string list, CodegenError> =
        let sentinel (t: IdlType) =
            match t with
            | TClosure
            | TFn _
            | TOpaque -> true
            | _ -> false

        /// A member's value, or `None` where the member is absent. Revision 524 (511.t4) — the
        /// TypeScript printer of the one presence rule's CONSTRUCTOR site.
        let fieldValue (f: IdlField) (mv: MemberValue) : Result<string option, CodegenError> =
            match mv with
            | MemberValue.IdentityDefault d ->
                if sentinel f.Type then
                    Ok(Some "null")
                else
                    tsDefaultLit idl disc f.Type d |> Result.map Some
            | MemberValue.Carries v
            | MemberValue.Optional v -> typescriptValue idl f.Type v |> Result.map Some
            | MemberValue.Absent
            | MemberValue.Placeholder
            | MemberValue.Parameter -> Ok None
            | MemberValue.Refused v -> Error(CodegenError.UnsupportedDefault(f.Type, v))

        Derive.defaultRecords ctx (fun _ -> true)
        |> Result.bind (fun records ->
            records
            |> List.map (fun r ->
                let extra =
                    match r.Kind with
                    | Some k -> [ tsDiscKey disc + ": " + SourceLit.tsString k.Tag ]
                    | None -> []

                // A member holding an inline declaration has no key on this host: its value's members
                // are the holder's own, at their wire keys, so its literal is spread into the holder's
                // as an authored value's is (`typescriptValue`).
                r.Members
                |> List.map (fun (f, mv) ->
                    fieldValue f mv
                    |> Result.map (
                        Option.map (fun lit ->
                            match tsInlineOf idl f with
                            | Some _ -> tsSpread lit
                            | None -> SourceLit.tsString f.Name + ": " + lit)
                    ))
                |> sequenceR
                |> Result.map (fun pieces ->
                    sprintf
                        "// `%s` with every field at the value a caller need not pass.\nconst default%s = { %s };"
                        r.Name
                        r.Name
                        (String.concat ", " (extra @ List.choose id pieces)),
                    "default" + r.Name))
            |> sequenceR)
        |> Result.map (fun xs -> xs |> List.map fst |> String.concat "\n\n", xs |> List.map snd)

    /// Emission 8 — `kindCategories`, `kindFieldNames`, `opFieldNames` as `Map`s of `Set`s and
    /// `envelopeFieldNames` as a `Set`, each in Ordinal order (the order the F# host's `Map` and
    /// `Set` iterate in).
    let private tsConstantsDecl (ctx: Decl) : string * string list =
        let ordinal (xs: string list) =
            xs
            |> List.distinct
            |> List.sortWith (fun a b -> System.String.CompareOrdinal(a, b))

        let setLit (xs: string list) =
            match ordinal xs with
            | [] -> "new Set()"
            | ys -> "new Set([" + (ys |> List.map SourceLit.tsString |> String.concat ", ") + "])"

        let mapLit (entries: (string * string list) list) =
            match
                entries
                |> List.sortWith (fun (a, _) (b, _) -> System.String.CompareOrdinal(a, b))
            with
            | [] -> "new Map()"
            | es ->
                "new Map(["
                + (es
                   |> List.map (fun (k, vs) -> sprintf "[%s, %s]" (SourceLit.tsString k) (setLit vs))
                   |> String.concat ", ")
                + "])"

        let c = Derive.constants ctx

        // Revision 722 (DECISIONS.md D284) — this host's object for a kind or an op IS its wire object,
        // so an inline declaration's members are keys of it and the field that holds the declaration
        // is not: the names are the keys `typescriptDeclarations` types for the owner. The F# host's
        // value keeps the grouping field, and its constant names that field.
        //
        // A HOST-ONLY member is named wherever it is declared, as the F# derivation names it
        // ([[Derive.constants]] lists every declared field): the owner's own, an inline record's and
        // a presence-keyed case's alike. It is a key of the host object, typed by the declaration
        // file, though never on the wire.
        let hostKeys (owners: IdlKind list) =
            owners
            |> List.map (fun o ->
                o.Tag,
                o.Fields
                |> List.collect (fun f ->
                    match tsInlineOf ctx.Idl f with
                    | Some(InlineSlot.Record r) -> r.Fields |> List.map _.Name
                    | Some(InlineSlot.Keyed(u, _)) ->
                        u.Cases |> List.collect (fun c -> c.Fields |> List.map _.Name) |> List.distinct
                    | None -> [ f.Name ]))

        [ "// Revision 380 — VOCABULARY CONSTANTS. The kind tags of each declared category."
          "const kindCategories = " + mapLit c.Categories + ";"
          ""
          "// The wire field names of each kind."
          "const kindFieldNames = " + mapLit (hostKeys ctx.Kinds) + ";"
          ""
          "// The wire field names of the node envelope."
          "const envelopeFieldNames = " + setLit c.Envelope + ";"
          ""
          "// The wire field names of each tree op."
          "const opFieldNames = " + mapLit (hostKeys ctx.Idl.Ops) + ";" ]
        |> String.concat "\n",
        [ "kindCategories"; "kindFieldNames"; "envelopeFieldNames"; "opFieldNames" ]

    // ---- the collecting decoders (Revision 377's `SpecDecoders`) ----

    /// Revision 524 — the TypeScript COLLECTING decoder printer, derived from [[tsDecPrinter]]
    /// ([[SlotTraversal.collecting]]): a leaf is the short-circuiting decoder, which refuses once.
    let private tsColPrinter: SlotPrinter =
        SlotTraversal.collecting
            tsDecPrinter
            id
            { tsDecPrinter with
                Var = fun v -> "col" + v
                Named = fun n -> "col" + n
                Generic = fun n args -> "((x) => col" + n + "(" + String.concat ", " (List.map snd args) + ", x))"
                Node = "colNode"
                List = fun c -> "cList(" + c + ")"
                Map = fun c -> "cMap(" + c + ")" }

    /// The collecting member reader: [[tsMemberDecPrinter]]'s presence, read through
    /// [[tsColPrinter]].
    let private tsColMemberPrinter (idl: Idl) (disc: string) : MemberDecPrinter =
        { tsMemberDecPrinter idl disc with
            Slot = tsColPrinter
            Req = fun key o c -> "cReq(" + key + ", " + o + ", " + c + ")"
            Opt = fun key o c -> "cOpt(" + key + ", " + o + ", " + c + ")"
            Def = fun key o c lit -> "cDef(" + key + ", " + o + ", " + c + ", " + lit + ")"
            // Revision 722 — an inline declaration's members, read collecting from the object they sit on.
            Inline =
                fun o f ->
                    match tsInlineOf idl f, f.Opt with
                    | Some(InlineSlot.Keyed(u, keyed)), Required ->
                        Some(Ok(tsSpread ("dKeyed(colMembers" + u.Name + "(" + o + "), " + tsKeyedFirst keyed + ")")))
                    | Some(InlineSlot.Keyed(u, _)), _ -> Some(Ok(tsSpread ("colMembers" + u.Name + "(" + o + ")")))
                    // Revision 732 — an inline record applied to arguments is handed one collecting
                    // decoder per argument, as the short-circuiting reader is handed one decoder.
                    | Some(InlineSlot.Record r), _ -> Some(tsInlineRecordCall "col" tsColPrinter r o)
                    | None, _ -> None }

    /// Read every member in declaration order and then run each of `checks`, then build the object
    /// [[tsFieldObject]] builds — the same keys in the same order, an inline member's spread in — or
    /// throw every read's refusals, in that order.
    let private tsColObjectWith
        (indent: string)
        (extra: (string * string) list)
        (members: (IdlField * string) list)
        (checks: string list)
        =
        let pairs =
            (extra |> List.map (fun (k, v) -> k + ": " + v))
            @ (members
               |> List.mapi (fun i (f, r) ->
                   if tsIsSpread r then
                       tsSpread ("v[" + string i + "]")
                   else
                       SourceLit.tsString f.Name + ": v[" + string i + "]"))

        let literal = "{ " + String.concat ", " pairs + " }"

        let reads =
            (members |> List.map (fun (_, r) -> if tsIsSpread r then r.Substring 3 else r))
            @ checks

        match reads with
        | [] -> indent + "return " + literal + ";"
        | _ ->
            indent
            + "const v = cAll(["
            + (reads |> List.map (fun r -> "() => " + r) |> String.concat ", ")
            + "]);\n"
            + indent
            + "return "
            + literal
            + ";"

    /// [[tsColObjectWith]] with no check beyond the members' own reads.
    let private tsColObject (indent: string) (extra: (string * string) list) (members: (IdlField * string) list) =
        tsColObjectWith indent extra members []

    let private tsColUnion
        (decl: Decl)
        (disc: string)
        (read: IdlField list -> Result<(IdlField * string) list, CodegenError>)
        (u: IdlUnion)
        =
        let argList = tsCodecParams "col" u.Params + "j"

        UnionTraversal.decoder
            { Read = read
              Slot = tsColPrinter
              Arm =
                fun _ c members ->
                    "      case "
                    + SourceLit.tsString (u.WireTagOf c.Tag)
                    + ": {\n"
                    + tsColObject "        " [ tsDiscKey disc, SourceLit.tsString (u.WireTagOf c.Tag) ] members
                    + "\n      }"
              // A transparent union reads its single-field case bare, collecting through it.
              Bare =
                fun _ c f cfn ->
                    "  return { "
                    + tsDiscKey disc
                    + ": "
                    + SourceLit.tsString (u.WireTagOf c.Tag)
                    + ", "
                    + SourceLit.tsString f.Name
                    + ": "
                    + cfn
                    + "(j) };"
              NoBare =
                fun _ ->
                    "  return dFail('WrongKind', 'object', "
                    + SourceLit.tsString ("expected a " + u.Name + " object")
                    + ");"
              Union =
                fun _ arms untagged ->
                    "function col"
                    + u.Name
                    + "("
                    + argList
                    + ") {\n"
                    + "  if (isObj(j)) {\n    const fs = j;\n    switch (dTag(j)) {\n"
                    + String.concat "\n" arms
                    + "\n      default: return dUnknown("
                    + SourceLit.tsString (oneOf (u.Cases |> List.map (fun c -> u.WireTagOf c.Tag)))
                    + ", "
                    + SourceLit.tsString ("unknown " + u.Name + " case: ")
                    + " + "
                    + tsDiscProp disc "j"
                    + ");\n    }\n  }"
                    + "\n"
                    + untagged
                    + "\n}" }
            decl
            u

    /// The collecting prelude: the refusal LIST a collecting decoder throws, and the readers that
    /// gather it. It states the defect order, which a test pins.
    let private tsCollectingPrelude = (Template.text "ts-collecting-prelude.js")

    /// The collecting prelude, the collecting decoders (node kind, node, unions, records, specs)
    /// and the public entries: per kind `decode<Tag>Spec` / `decode<Tag>SpecAll` over the kind's
    /// object, per node `decodeNodeJson` / `decodeNodeJsonAll` over a parsed value and
    /// `decodeNodeAll` over text — each answering `decodeNode`'s `{ ok, value }` / `{ ok, error }`,
    /// the collecting ones `{ ok: false, errors }`.
    let private tsCollectingDecl (decl: Decl) (disc: string) : Result<string * string list, CodegenError> =
        let idl, kinds = decl.Idl, decl.Kinds

        let colKind =
            "function colKind(j) {\n  if (!isObj(j)) return dFail('WrongKind', 'object', 'expected a kind object');\n  switch (dTag(j)) {\n"
            + (kinds
               |> List.map (fun k -> "    case " + SourceLit.tsString k.Tag + ": return col" + k.Tag + "Spec(j);")
               |> String.concat "\n")
            + "\n    default: return dUnknown("
            + SourceLit.tsString (oneOf (kinds |> List.map _.Tag))
            + ", 'unknown node kind: ' + "
            + tsDiscProp disc "j"
            + ");\n  }\n}"

        let colNode (envelope: (IdlField * string) list) =
            let kindRead =
                match decl.Envelope.Kind with
                | KindPlacement.NestedUnder key -> "cReq(" + SourceLit.tsStringSingle key + ", fs, colKind)"
                | KindPlacement.Merged -> "colKind(j)"

            let reads =
                [ "dReq('id', fs, dStr)"; kindRead ] @ (envelope |> List.map snd)
                |> List.map (fun r -> "() => " + r)
                |> String.concat ", "

            let envelopeAssigns =
                decl.Envelope.Members
                |> List.mapi (fun i f -> sprintf ", %s: v[%d]" (SourceLit.tsKey f.Name) (i + 2))
                |> String.concat ""

            let build =
                match decl.Envelope.Kind with
                | KindPlacement.NestedUnder key ->
                    "{ id: v[0], " + SourceLit.tsKey key + ": v[1]" + envelopeAssigns + " }"
                | KindPlacement.Merged -> "Object.assign({}, v[1], { id: v[0]" + envelopeAssigns + " })"

            "function colNode(j) {\n  const fs = dObj(j);\n  const v = cAll(["
            + reads
            + "]);\n  return "
            + build
            + ";\n}"

        // Revision 732 — a generic record's collecting decoder takes one collecting decoder per type
        // parameter ahead of the value, as a generic union's does ([[tsCodecParams]]).
        let objectDecoder
            (name: string)
            (pars: string list)
            (extra: (string * string) list)
            (members: (IdlField * string) list)
            =
            "function col"
            + name
            + "("
            + tsCodecParams "col" pars
            + "j) {\n  const fs = dObj(j);\n"
            + tsColObject "  " extra members
            + "\n}"

        let group =
            CollectingTraversal.group
                { Dec = tsMemberDecPrinter idl disc
                  Col = tsColMemberPrinter idl disc
                  Lift = id
                  // Revision 722 — an inline declaration is read from its holder's members: a
                  // presence-keyed union by [[tsKeyedReader]], every defect of the picked case
                  // collected and each synthesised member's check after the case's own reads.
                  Union =
                    fun read u ->
                        match u.Discrimination with
                        | UnionDiscrimination.ByPresence keyed ->
                            tsKeyedReader "col" idl read (tsColObjectWith "      " []) u keyed
                        | UnionDiscrimination.Tagged -> tsColUnion decl disc read u
                  NodeKind = colKind
                  Node = colNode
                  Record =
                    fun r members ->
                        if r.Inline then
                            "function colMembers"
                            + r.Name
                            + "("
                            + tsCodecParams "col" r.Params
                            + "fs) {\n"
                            + tsColObject "  " [] members
                            + "\n}"
                        else
                            objectDecoder r.Name r.Params [] members
                  ReadsSpec = fun _ -> true
                  Spec =
                    fun k members ->
                        objectDecoder
                            (k.Tag + "Spec")
                            []
                            [ tsDiscKey disc, SourceLit.tsString k.Tag ]
                            (defaultArg members []) }
                decl

        let entries =
            [ yield
                  """// The public per-spec decoders. `decode<Tag>Spec` reads one kind's object (a parsed value) and
// answers its FIRST defect, as `{ ok: false, error }`; `decode<Tag>SpecAll` reads the same object and
// answers EVERY defect, as `{ ok: false, errors }`, in the order stated above. Each defect carries
// `decodeNode`'s members: `{ code, path, expected, message }`.
const cDefect = (e) => ({ code: e.code, path: e.path, expected: e.expected, message: e.message });
const cFirstOf = (read) => {
  try {
    dFloatTok = false;
    return { ok: true, value: read() };
  } catch (e) {
    if (!(e instanceof DecodeFault)) throw e;
    return { ok: false, error: cDefect(e) };
  }
};
const cEveryOf = (read) => {
  try {
    dFloatTok = false;
    return { ok: true, value: read() };
  } catch (e) {
    if (e instanceof DecodeFault) return { ok: false, errors: [cDefect(e)] };
    if (e instanceof DecodeFaults) return { ok: false, errors: e.faults.map(cDefect) };
    throw e;
  }
};"""
              for k in kinds do
                  yield sprintf "function decode%sSpec(j) {\n  return cFirstOf(() => dec%sSpec(j));\n}" k.Tag k.Tag
                  yield sprintf "function decode%sSpecAll(j) {\n  return cEveryOf(() => col%sSpec(j));\n}" k.Tag k.Tag
              yield
                  "// The whole node over a parsed value: the first defect, or every defect.\nfunction decodeNodeJson(j) {\n  return cFirstOf(() => decNode(j));\n}"
              yield "function decodeNodeJsonAll(j) {\n  return cEveryOf(() => colNode(j));\n}"
              yield
                  "// `decodeNode`'s collecting twin: a parser refusal is the one defect, else every defect.\nfunction decodeNodeAll(s) {\n  return cEveryOf(() => {\n    const root = dParse(s);\n    dFloatTok = false;\n    return colNode(root);\n  });\n}" ]
            |> String.concat "\n\n"

        let names =
            (kinds
             |> List.collect (fun k -> [ "decode" + k.Tag + "Spec"; "decode" + k.Tag + "SpecAll" ]))
            @ [ "decodeNodeJson"; "decodeNodeJsonAll"; "decodeNodeAll" ]

        group
        |> Result.map (fun g -> [ tsCollectingPrelude; g; entries ] |> String.concat "\n\n", names)

    // ---- Revision 381 — the derived members' DECLARATIONS ----

    /// One derived emission: the module text, the names its `export` names, and one declaration
    /// per exported name, for the declaration file. Built in ONE place for both files, so a member
    /// the module emits and the declaration the file writes for it are chosen by the same request
    /// and typed from the same analysis.
    type private DerivedPart =
        { Text: string
          Names: string list
          Decls: string list }

    /// The union of a kind list's wire tags as TypeScript string-literal types, `never` for none.
    let private tsTagUnion (kinds: IdlKind list) =
        match kinds with
        | [] -> "never"
        | _ -> kinds |> List.map (fun k -> SourceLit.tsString k.Tag) |> String.concat " | "

    /// `StructuralAccess` — the four access members and the witness object over them.
    let private structuralDecls (kinds: IdlKind list) : string list =
        let tag = tsTagUnion kinds

        [ "export declare function wireTag(n: Node): " + tag + ";"
          "export declare const allWireTags: ReadonlyArray<" + tag + ">;"
          "export declare function children(n: Node): Array<Node>;"
          "export declare function withChildren(kids: Array<Node>, n: Node): Node;"
          "export declare const nodeWitness: { id(n: Node): string; kindTag(n: Node): "
          + tag
          + "; children(n: Node): Array<Node>; replaceChildren(n: Node, kids: Array<Node>): Node };" ]

    /// `KeyedPositions` — the keyed walk and its witness object.
    let private keyedDecls: string list =
        [ "export declare function keyedChildren(n: Node): Array<Node>;"
          "export declare function withKeyedChildren(kids: Array<Node>, n: Node): Node;"
          "export declare const keyedWitness: { surface: string; keyedChildren(n: Node): Array<Node>; replaceKeyedChildren(n: Node, kids: Array<Node>): Node; placeKeyedChild(n: Node, id: string): Node | undefined; idsUnique(root: Node): boolean };" ]

    /// `SlotsOf T` — the pairs hold a `T`; a generic union's or (Revision 732) a generic record's
    /// instantiations differ field by field, so its pairs hold `unknown`, the F# host's `obj`, for
    /// the same reason.
    let private slotsDecls (ctx: Decl) (typeName: string) : string list =
        let generic =
            (ctx.Unions
             |> List.exists (fun u -> u.Name = typeName && not (List.isEmpty u.Params)))
            || (ctx.Records
                |> List.exists (fun r -> r.Name = typeName && not (List.isEmpty r.Params)))

        let elem = if generic then "unknown" else typeName

        [ sprintf "export declare function slotsOf%s(n: Node): Array<[string, %s]>;" typeName elem ]

    /// `Fold U` / `Projections (U, fields)` — the object they are exported as: `fold<S>(folder,
    /// state, v)` and one method per projected field, `T` where every case carries the field and
    /// none optionally, `T | undefined` otherwise. A generic union's parameters are each method's.
    let private unionModuleDecls (u: IdlUnion) (folds: bool) (fields: string list) : Result<string list, CodegenError> =
        let self = u.Name + tsGeneric u.Params

        let rec stateName (s: string) =
            if List.contains s u.Params then stateName (s + "_") else s

        let st = stateName "S"

        let foldDecl =
            sprintf
                "  fold%s(folder: (state: %s, v: %s) => %s, state: %s, v: %s): %s;"
                (tsGeneric (st :: u.Params))
                st
                self
                st
                st
                self
                st

        let projectionDecl (field: string) =
            let carried =
                u.Cases
                |> List.choose (fun c -> c.Fields |> List.tryFind (fun f -> f.Name = field))

            let alwaysPresent =
                List.length carried = List.length u.Cases
                && carried
                   |> List.forall (fun f ->
                       match f.Opt with
                       | Optional
                       | HostOnly -> false
                       | Required
                       | OmitDefault _ -> true)

            // The F# path refused a projection no case carries before this is reached.
            let ty =
                match carried with
                | f :: _ -> tsDeclType f.Type
                | [] -> Ok "never"

            ty
            |> Result.map (fun ty ->
                sprintf
                    "  %s%s(v: %s): %s;"
                    (SourceLit.tsKey field)
                    (tsGeneric u.Params)
                    self
                    (if alwaysPresent then ty else ty + " | undefined"))

        (if folds then [ Ok foldDecl ] else []) @ (fields |> List.map projectionDecl)
        |> sequenceR
        |> Result.map (fun members ->
            [ sprintf "export declare const %s: {\n%s\n};" u.Name (String.concat "\n" members) ])

    /// `VocabularyConstants` — `Map`s of `Set`s and a `Set`, declared read-only.
    let private constantsDecls (kinds: IdlKind list) : string list =
        let tag = tsTagUnion kinds

        [ "export declare const kindCategories: ReadonlyMap<string, ReadonlySet<"
          + tag
          + ">>;"
          "export declare const kindFieldNames: ReadonlyMap<"
          + tag
          + ", ReadonlySet<string>>;"
          "export declare const envelopeFieldNames: ReadonlySet<string>;"
          "export declare const opFieldNames: ReadonlyMap<string, ReadonlySet<string>>;" ]

    /// `SpecDecoders` — the public decoders' answers: the first defect as `decodeNode`'s `error`,
    /// or every defect, in order, as `errors`.
    let private collectingDecls (kinds: IdlKind list) : string list =
        let first v =
            "{ ok: true; value: " + v + " } | { ok: false; error: " + refusalTypeName + " }"

        let every v =
            "{ ok: true; value: "
            + v
            + " } | { ok: false; errors: Array<"
            + refusalTypeName
            + "> }"

        [ for k in kinds do
              yield sprintf "export declare function decode%sSpec(j: unknown): %s;" k.Tag (first (k.Tag + "Spec"))
              yield sprintf "export declare function decode%sSpecAll(j: unknown): %s;" k.Tag (every (k.Tag + "Spec"))
          yield "export declare function decodeNodeJson(j: unknown): " + first "Node" + ";"
          yield "export declare function decodeNodeJsonAll(j: unknown): " + every "Node" + ";"
          yield "export declare function decodeNodeAll(s: string): " + every "Node" + ";" ]

    /// Revision 380/381 — the requested derivations as parts, admitted exactly when the F# path
    /// admits them. `None` when nothing is requested: the plain module and the plain declarations.
    let private tsDerivedParts (requests: Derivation list) (ctx: Decl) : Result<DerivedPart list option, CodegenError> =
        let decoders = List.contains Derivation.SpecDecoders requests

        if List.isEmpty requests then
            Ok None
        else
            let idl, kinds = ctx.Idl, ctx.Kinds
            let disc = idl.Wire.Discriminator
            let flat = ctx.Envelope.Kind = KindPlacement.Merged

            let has r = List.contains r requests

            let publicAccess = has Derivation.StructuralAccess || has Derivation.KeyedPositions

            // Revision 511 (S12) — admission is the one derivation admission, over this host's
            // resolution: no host projections, because a projection is F# source.
            let admitted = FSharpCodec.admitDerivations ctx requests

            let slots =
                requests
                |> List.choose (fun r ->
                    match r with
                    | Derivation.SlotsOf t -> Some t
                    | _ -> None)
                |> List.distinct

            let part (text: string, names: string list) (decls: string list) =
                { Text = text
                  Names = names
                  Decls = decls }

            let unionModules () =
                match tsUnionModulesDecl ctx requests with
                | Error e -> [ Error e ]
                | Ok modules ->
                    modules
                    |> List.map (fun (u, folds, fields, emitted) ->
                        unionModuleDecls u folds fields |> Result.map (part emitted))

            // `default<N>` is a value of the declared type `N`: a `<Tag>Spec` or a record. Revision 732 —
            // a generic record's default holds no value at a parameter (a member at one has no default
            // to stand at), so it is declared at `never` in every parameter, which is assignable to the
            // record at any argument: the F# host's `default<N><'T>: N<'T>`.
            let defaultDecls (names: string list) =
                names
                |> List.map (fun n ->
                    let declared = n.Substring "default".Length

                    let pars =
                        ctx.Records
                        |> List.tryFind (fun r -> r.Name = declared)
                        |> Option.map _.Params
                        |> Option.defaultValue []

                    sprintf
                        "export declare const %s: %s%s;"
                        n
                        declared
                        (tsGeneric (pars |> List.map (fun _ -> "never"))))

            admitted
            |> Result.bind (fun () ->
                [ (if publicAccess then
                       [ tsStructuralDecl disc flat kinds
                         |> Result.map (fun e -> part e (structuralDecls kinds)) ]
                   else
                       [])
                  (if has Derivation.KeyedPositions then
                       [ tsKeyedDecl disc flat ctx |> Result.map (fun e -> part e keyedDecls) ]
                   else
                       [])
                  (match tsInlineValuesRead ctx requests with
                   | [] -> []
                   | read ->
                       [ Ok(
                             part
                                 (String.concat "\n\n" (tsHeldMembersHelper :: List.map tsInlineValueDecl read), [])
                                 []
                         ) ])
                  slots
                  |> List.map (fun t -> Ok(part (tsSlotsDecl disc flat ctx t) (slotsDecls ctx t)))
                  (if has Derivation.DefaultRecords then
                       [ tsDefaultRecordsDecl idl disc ctx
                         |> Result.map (fun (text, names) -> part (text, names) (defaultDecls names)) ]
                   else
                       [])
                  (if has Derivation.VocabularyConstants then
                       [ Ok(part (tsConstantsDecl ctx) (constantsDecls kinds)) ]
                   else
                       [])
                  unionModules ()
                  (if decoders then
                       [ tsCollectingDecl ctx disc
                         |> Result.map (fun emitted -> part emitted (collectingDecls kinds)) ]
                   else
                       []) ]
                |> List.concat
                |> sequenceR
                |> Result.map Some)

    /// Revision 380 — `typescriptModule` plus the requested derivations, appended after its members
    /// with one further `export` naming them; no request IS `typescriptModule`,
    /// byte for byte. A request the F# path refuses is refused here with the F# path's error.
    let typescriptModuleDerived (requests: Derivation list) (decl: Decl) : Result<string, CodegenError> =
        let idl = decl.Idl

        typescriptModuleBody decl
        |> Result.bind (fun baseText ->
            tsDerivedParts requests decl
            |> Result.map (fun parts ->
                match parts with
                | None -> tsModuleStamp idl baseText
                | Some parts ->
                    let texts = parts |> List.map _.Text

                    let exported =
                        match parts |> List.collect _.Names with
                        | [] -> []
                        | names -> [ "export { " + String.concat ", " names + " };" ]

                    String.concat "\n\n" ((baseText :: texts) @ exported)
                    |> normalizeEol
                    |> tsModuleStamp idl))

    /// Revision 381 — `typescriptDeclarations` plus one declaration per member the derived module
    /// exports, appended after the file's own; no request IS
    /// `typescriptDeclarations`, byte for byte, and a request is refused exactly as
    /// [[typescriptModuleDerived]] refuses it. The parts are the module's own, so the members the
    /// module exports and the members this file declares are chosen by one request list.
    ///
    /// A requested `MapMsg` is not declared, because the module exports nothing for it; the file's
    /// header comment says why.
    let typescriptDeclarationsDerived (requests: Derivation list) (decl: Decl) : Result<string, CodegenError> =
        let idl = decl.Idl

        typescriptDeclarationsBody decl
        |> Result.bind (fun baseText ->
            tsDerivedParts requests decl
            |> Result.map (fun parts ->
                match parts with
                | None -> tsDeclarationsStamp idl baseText
                | Some parts ->
                    let header =
                        [ yield
                              "// Revision 381 — the derived members the module was generated with are declared after its own, one declaration per exported name."
                          if List.contains Derivation.MapMsg requests then
                              yield
                                  "// `mapMsg` is not declared: the module emits no `mapMsg`, because this host holds a handler slot as its sentinel's `null` and carries no message type, so a message map has nothing to rewrite." ]
                        |> String.concat "\n"

                    // The derived lines head the unstamped file, directly under the stamp (Revision 505).
                    let headed = header + "\n" + baseText

                    let decls =
                        parts
                        |> List.map (fun p -> String.concat "\n" p.Decls)
                        |> List.filter (fun s -> s <> "")

                    String.concat "\n\n" (headed.TrimEnd '\n' :: decls) + "\n"
                    |> normalizeEol
                    |> tsDeclarationsStamp idl))
