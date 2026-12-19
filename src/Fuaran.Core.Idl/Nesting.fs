namespace Fuaran.Core.Idl

open Fuaran.Core

/// The owners' paths (Revision 520). A fault names the position of the declaration at fault in the
/// vocabulary's own lists, in declaration order: the path the same declaration has in the `idl.json`
/// it was read from, whose members these are (`Artifact.json`). Every rule of the declaration check
/// reports at one ([[Declare.errors]]), the nesting bound's ([[Nesting]]) among them.
module internal VocabularyPath =

    let key (k: string) = PathSegment.Key k
    let item (i: int) = PathSegment.Index i

    let fault (at: PathSegment list) (detail: string) : VocabularyFault = { At = at; Detail = detail }

    /// The path of field `j` of each declared owner of fields (Revision 520).
    let kindField (i: int) (j: int) =
        [ key "kinds"; item i; key "fields"; item j ]

    let opField (i: int) (j: int) =
        [ key "ops"; item i; key "fields"; item j ]

    let recordField (i: int) (j: int) =
        [ key "records"; item i; key "fields"; item j ]

    let caseField (i: int) (c: int) (j: int) =
        [ key "unions"; item i; key "cases"; item c; key "fields"; item j ]

    let envelopeField (j: int) = [ key "nodeFields"; item j ]

/// Revision 750 — the nesting bound (DECISIONS.md D316) as the declaration check asks it, first of all
/// its rules ([[gate]]), and as the sampler, the artifact's writer and the generators' value printer
/// ask it before they walk what no check admitted: each declared type expression measured, each
/// member of a generic declaration at the instantiations the vocabulary reaches, and each literal
/// where the encoder reads it.
module internal Nesting =

    open VocabularyPath

    /// Every field a vocabulary declares, at its path, named as its refusals name it, and beside the
    /// record (`true`) or union declaring it, where one does: each field of a kind, an op, a record, a
    /// union's case and the node envelope.
    let private fieldSites (idl: Idl) : (PathSegment list * string * IdlField * (bool * string) option) list =
        let fieldsOf owner declaring (fieldAt: int -> PathSegment list) (fields: IdlField list) =
            fields
            |> List.mapi (fun j f -> fieldAt j, sprintf "%s, field '%s'" owner f.Name, f, declaring)

        [ for i, k in List.indexed idl.Kinds do
              yield! fieldsOf (sprintf "kind '%s'" k.Tag) None (kindField i) k.Fields
          for i, o in List.indexed idl.Ops do
              yield! fieldsOf (sprintf "op '%s'" o.Tag) None (opField i) o.Fields
          for i, r in List.indexed idl.Records do
              yield! fieldsOf (sprintf "record '%s'" r.Name) (Some(true, r.Name)) (recordField i) r.Fields
          for i, u in List.indexed idl.Unions do
              for c, case in List.indexed u.Cases do
                  yield!
                      fieldsOf
                          (sprintf "union '%s' case '%s'" u.Name case.Tag)
                          (Some(false, u.Name))
                          (caseField i c)
                          case.Fields
          yield! fieldsOf "the node envelope" None envelopeField idl.NodeFields ]

    /// Revision 750 — every type expression a vocabulary declares, at its path and named as its refusals
    /// name it (`kind 'K', field 'x'`): each field of a kind, an op, a record, a union's case and the
    /// node envelope, and each argument and result of a contract's method. What the nesting bound
    /// ([[TypeDepth]]) is measured over, in this order.
    let typeSites (idl: Idl) : (PathSegment list * string * IdlType) list =
        [ for path, at, f, _ in fieldSites idl do
              path @ [ key "type" ], at, f.Type
          for i, c in List.indexed idl.Contracts do
              for j, m in List.indexed c.Methods do
                  let at = sprintf "method '%s'" (Contract.methodName c.Name m.Id)
                  let mAt = [ key "contracts"; item i; key "methods"; item j ]

                  for k, a in List.indexed m.Arguments do
                      mAt @ [ key "arguments"; item k; key "type" ], sprintf "%s: argument '%s'" at a.Name, a.Type

                  match m.Result with
                  | Some t -> mAt @ [ key "result" ], at + ": its result", t
                  | None -> () ]

    /// Revision 750 — the first type deeper than [[TypeDepth.limit]] at which the encoder reads a part of
    /// the literal `v` at `t`, if one is. A reference's members are read at its arguments, so a literal
    /// that descends through a declaration growing its own argument (`G<T> { next: G<list<T>> }`) is read
    /// at a type deeper at each level: this follows the encoder's descent, without recursion, and stops
    /// at the first type past the bound, before anything deeper is built. A type variable stands for as
    /// many levels as `bound` gives it ([[TypeDepth.under]]). The generators' value printer asks it of a
    /// caller's value too (the code generator's `ValueTraversal.value`).
    let literalPastLimit (idl: Idl) (bound: string -> int) (t: IdlType) (v: IdlValue) : IdlType option =
        let work = System.Collections.Generic.Stack<IdlType * IdlValue>()

        let measured =
            System.Collections.Generic.Dictionary<IdlType, int>(HashIdentity.Reference)

        let mutable found = None

        let depth (t: IdlType) =
            match measured.TryGetValue t with
            | true, d -> d
            | false, _ ->
                let d = TypeDepth.under bound t
                measured[t] <- d
                d

        let members (fields: IdlField list) (authored: (string * IdlValue) list) =
            for f in fields do
                match authored |> List.tryFind (fun (n, _) -> n = f.Name) with
                | Some(_, x) when x <> VAbsent -> work.Push((f.Type, x))
                | _ -> ()

        work.Push((t, v))

        while found.IsNone && work.Count > 0 do
            let t, v = work.Pop()

            if depth t > TypeDepth.limit then
                found <- Some t
            else
                match WireForm.ofType idl t, v with
                | WireForm.Union u, VUnion(tag, fields) ->
                    match u.Binding, u.Decl.CaseByWireTag tag with
                    | Some binding, Some c -> members (WireForm.caseFields binding c) fields
                    | _ -> ()
                | WireForm.Record r, VRecord fields ->
                    match r.Binding with
                    | Some binding -> members (WireForm.recordFields binding r.Decl) fields
                    | None -> ()
                | WireForm.Kind, VUnion(tag, fields)
                | WireForm.Node, VNode(_, tag, fields) ->
                    match IdlLookup.tryKind idl tag with
                    | Some k -> members k.Fields fields
                    | None -> ()
                | WireForm.Node, VNodeEnv(_, envelope, tag, fields) ->
                    members idl.NodeFields envelope

                    match IdlLookup.tryKind idl tag with
                    | Some k -> members k.Fields fields
                    | None -> ()
                | WireForm.Op, VUnion(tag, fields) ->
                    match idl.Ops |> List.tryFind (fun o -> o.Tag = tag) with
                    | Some o -> members o.Fields fields
                    | None -> ()
                | WireForm.Map inner, VMap entries ->
                    for _, x in entries do
                        work.Push((inner, x))
                | WireForm.List inner, VList xs
                | WireForm.Set inner, VList xs ->
                    for x in xs do
                        work.Push((inner, x))
                | WireForm.Tuple components, VList xs when List.length xs = List.length components ->
                    for c, x in List.zip components xs do
                        work.Push((c, x))
                | WireForm.KeyedMap(k, inner), VList pairs ->
                    for pair in pairs do
                        match pair with
                        | VList [ key; x ] ->
                            work.Push((k, key))
                            work.Push((inner, x))
                        | _ -> ()
                | _ -> ()

        found

    /// Revision 750 — each declared type expression that nests deeper than [[TypeDepth.limit]], refused
    /// at its path ([[typeSites]]), measured without recursion. The first rule [[Declare.errors]]
    /// asks, and the one the artifact's writer asks before it walks a vocabulary no check admitted.
    let faults (idl: Idl) : VocabularyFault list =
        [ for path, at, t in typeSites idl do
              if TypeDepth.measure t > TypeDepth.limit then
                  fault path (TypeDepth.refusal at None) ]

    /// The types every instantiation walk starts from: the wire members of each owner that declares
    /// no type parameter (a kind, an op, the node envelope, a union or a record declaring none) and
    /// each contract method's arguments and result.
    let instantiationRoots (idl: Idl) : IdlType list =
        let wire = Instantiations.wire.Members

        [ for k in idl.Kinds @ idl.Ops do
              yield! wire k.Fields
          yield! wire idl.NodeFields
          for u in idl.Unions do
              if List.isEmpty u.Params then
                  yield! u.Cases |> List.collect (fun c -> wire c.Fields)
          for r in idl.Records do
              if List.isEmpty r.Params then
                  yield! wire r.Fields ]
        |> List.map _.Type
        |> fun owned ->
            owned
            @ (idl.Contracts
               |> List.collect _.Methods
               |> List.collect (fun m -> (m.Arguments |> List.map _.Type) @ Option.toList m.Result))

    /// Revision 750 — a member of a generic declaration whose type nests deeper than [[TypeDepth.limit]]
    /// at an instantiation the vocabulary reaches ([[Instantiations.pastLimitIn]]), refused at the
    /// member's path, naming the declaration and the instantiation. Asked only where every declared
    /// type is within the limit, and only of a vocabulary that declares a parameter.
    let private instantiationFaults (idl: Idl) (depths: Lazy<Instantiations.ArgumentDepths>) =
        let generic =
            idl.Unions |> List.exists (fun u -> not u.Params.IsEmpty)
            || idl.Records |> List.exists (fun r -> not r.Params.IsEmpty)

        if not generic then
            []
        else
            match Instantiations.pastLimitIn (depths.Force()) with
            | None -> []
            | Some past ->
                let isIt (f: IdlField) =
                    LanguagePrimitives.PhysicalEquality f.Type past.Member

                let spelled = past.At |> Option.map Instantiations.spellAbbreviated

                let found =
                    match Instantiations.named past.Declaration with
                    | "union", name ->
                        idl.Unions
                        |> List.tryFindIndex (fun u -> u.Name = name)
                        |> Option.bind (fun i ->
                            let u = idl.Unions[i]

                            u.Cases
                            |> List.indexed
                            |> List.tryPick (fun (c, case) ->
                                case.Fields
                                |> List.tryFindIndex isIt
                                |> Option.map (fun j ->
                                    caseField i c j @ [ key "type" ],
                                    sprintf "union '%s' case '%s', field '%s'" u.Name case.Tag case.Fields[j].Name)))
                    | _, name ->
                        idl.Records
                        |> List.tryFindIndex (fun r -> r.Name = name)
                        |> Option.bind (fun i ->
                            let r = idl.Records[i]

                            r.Fields
                            |> List.tryFindIndex isIt
                            |> Option.map (fun j ->
                                recordField i j @ [ key "type" ],
                                sprintf "record '%s', field '%s'" r.Name r.Fields[j].Name))

                match found with
                | Some(path, at) ->
                    [ fault
                          path
                          (TypeDepth.refusal
                              at
                              (spelled |> Option.orElse (Some "an instantiation the vocabulary reaches"))) ]
                | None -> [ fault [] (TypeDepth.refusal past.Declaration spelled) ]

    /// Revision 750 — each literal the encoder would read at a type past the bound ([[literalPastLimit]]),
    /// refused at its path: an omit-at-default value at its field's declared type, a declared default
    /// at its slot's, a contract argument's omit-at-default value at the argument's type, and a value a
    /// presence-keyed case synthesises at the type of the member it synthesises. A parameter stands for
    /// the deepest argument the vocabulary gives it ([[Instantiations.parameterDepth]]); a literal read
    /// through a parameter, at the argument, is read by the rule that judges it at each instantiation.
    /// Each walk reads only the literal it is handed, so a value that names its own declaration, or
    /// synthesised values that reach each other, are never entered here.
    let private literalFaults (idl: Idl) (depths: Lazy<Instantiations.ArgumentDepths>) =
        let what = "the omit-at-default value"

        let bound (declaring: (bool * string) option) =
            match declaring with
            | Some(isRecord, name) -> Instantiations.parameterDepth (depths.Force()) isRecord name
            | None -> fun _ -> 1

        [ for path, at, f, declaring in fieldSites idl do
              match f.Opt with
              | OmitDefault d when (literalPastLimit idl (bound declaring) f.Type d).IsSome ->
                  fault (path @ [ key "optionality"; key "default" ]) (TypeDepth.literalRefusal at what None)
              | _ -> ()
          for i, d in List.indexed idl.Defaults do
              let owner =
                  if d.Kind = "" then
                      Some idl.NodeFields
                  else
                      IdlLookup.tryKind idl d.Kind |> Option.map _.Fields

              match owner |> Option.bind (List.tryFind (fun f -> f.Name = d.Field)) with
              | Some f when (literalPastLimit idl (fun _ -> 1) f.Type d.Value).IsSome ->
                  let at =
                      if d.Kind = "" then
                          sprintf "default for envelope field '%s'" d.Field
                      else
                          sprintf "default for '%s.%s'" d.Kind d.Field

                  fault [ key "defaults"; item i; key "value" ] (TypeDepth.literalRefusal at "the value" None)
              | _ -> ()
          for i, c in List.indexed idl.Contracts do
              for j, m in List.indexed c.Methods do
                  for k, a in List.indexed m.Arguments do
                      match a.Opt with
                      | OmitDefault d when (literalPastLimit idl (fun _ -> 1) a.Type d).IsSome ->
                          fault
                              [ key "contracts"
                                item i
                                key "methods"
                                item j
                                key "arguments"
                                item k
                                key "optionality"
                                key "default" ]
                              (TypeDepth.literalRefusal
                                  (sprintf "method '%s': argument '%s'" (Contract.methodName c.Name m.Id) a.Name)
                                  what
                                  None)
                      | _ -> ()
          for i, u in List.indexed idl.Unions do
              match u.Discrimination with
              | UnionDiscrimination.ByPresence keyed ->
                  for r, kc in List.indexed keyed do
                      for name, v in kc.Synthesised do
                          // The member the encoder writes it at, found as `Encode.encodeKeyed` finds it.
                          let synthesises =
                              u.Cases
                              |> List.tryPick (fun o -> o.Fields |> List.tryFind (fun f -> f.Name = name))

                          match synthesises with
                          | Some f when (literalPastLimit idl (fun _ -> 1) f.Type v).IsSome ->
                              fault
                                  [ key "unions"; item i; key "byPresence"; item r; key "synthesised"; key name ]
                                  (TypeDepth.literalRefusal
                                      (sprintf "union '%s', case '%s'" u.Name kc.Case)
                                      (sprintf "the value it synthesises for member '%s'" name)
                                      None)
                          | _ -> ()
              | UnionDiscrimination.Tagged -> () ]

    /// Revision 750 — the nesting bound as the check asks it, first of all its rules: each declared type
    /// deeper than [[TypeDepth.limit]], or, where none is, the first member of a generic declaration that
    /// passes it at an instantiation the vocabulary reaches, and each literal read at a type past it.
    /// Also asked by the sampler before it draws.
    let gate (idl: Idl) : VocabularyFault list =
        match faults idl with
        | [] ->
            let depths = lazy (Instantiations.argumentDepths idl (instantiationRoots idl))
            instantiationFaults idl depths @ literalFaults idl depths
        | deep -> deep
