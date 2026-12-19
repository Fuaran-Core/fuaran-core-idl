namespace Fuaran.Core.Idl

open Fuaran.Core

/// Type-parameter substitution (Revision 292) — the ONE definition the encoder, the decoder,
/// the sampler and the generator share; the first three read it through the lowering
/// ([[WireForm]]'s union binding) since Revision 513.
///
/// It was written four times, and the copies had drifted: the sampler's mapped EVERY type
/// variable to the union's FIRST argument, so a two-parameter union sampled its second
/// parameter's slots at the first's type, and the decoder's bare-value arm zipped the
/// parameter list against the argument list without checking their lengths. Keyed by
/// parameter NAME, and bound only when the counts agree.
[<RequireQualifiedAccess>]
module TypeParams =

    /// `t` with every type variable the map names replaced by its binding, at any depth. A
    /// variable the map does not name is left in place, so an unbound one stays visible to
    /// the caller (the encoder refuses it by name; [[Declare.errors]] refuses it at
    /// declaration).
    ///
    /// Every case is named, so a type added to [[IdlType]] is placed here on purpose. Until
    /// Revision 732 the cases that hold no type were one wildcard, and a tuple, a set and a keyed
    /// map (Revision 639) fell into it: a member holding its parameter in one of them was admitted
    /// by [[Declare.errors]] and refused by the encoder at every instantiation. A hosted slot's
    /// declared wire form and a host function's signature hold types and are left as declared:
    /// the first cannot name a variable ([[Declare.hostedWireErrors]]), and the second is one
    /// sentinel on the wire whatever it names.
    let rec substitute (subst: Map<string, IdlType>) (t: IdlType) : IdlType =
        match t with
        | TVar v ->
            match Map.tryFind v subst with
            | Some r -> r
            | None -> t
        | TList inner -> TList(substitute subst inner)
        | TMap inner -> TMap(substitute subst inner)
        | TSet element -> TSet(substitute subst element)
        | TTuple components -> TTuple(List.map (substitute subst) components)
        | TKeyedMap(key, value) -> TKeyedMap(substitute subst key, substitute subst value)
        | TUnion(n, args) -> TUnion(n, List.map (substitute subst) args)
        | TRecord(n, args) -> TRecord(n, List.map (substitute subst) args)
        | TStr
        | TInt
        | TBool
        | TFloat
        | TEnum _
        | TNode
        | TClosure
        | TFn _
        | TOpaque
        | TJson
        | THosted _
        | TKind
        | TOp
        | TInt64
        | TDecimal
        | TBytes
        | TTimeOfDay
        | TDuration -> t

    /// Each parameter keyed by its name to the argument at its position, or `None` when the
    /// counts differ, so no caller ever zips two lists of different length.
    let private bindNames (pars: string list) (args: IdlType list) : Map<string, IdlType> option =
        if List.length pars = List.length args then
            Some(Map.ofList (List.zip pars args))
        else
            None

    /// The substitution an instantiation `TUnion(u.Name, args)` binds — each parameter keyed
    /// by its name to the argument at its position — or `None` when the counts differ.
    let bind (u: IdlUnion) (args: IdlType list) : Map<string, IdlType> option = bindNames u.Params args

    /// The substitution an instantiation `TRecord(r.Name, args)` binds (Revision 732), as [[bind]]
    /// answers a union's.
    let bindRecord (r: IdlRecord) (args: IdlType list) : Map<string, IdlType> option = bindNames r.Params args

/// What a walk over the types a type holds reads of it. Every case of [[IdlType]] is named once,
/// here, so a walker that matches these cases is exhaustive by the compiler's check and a type
/// added to [[IdlType]] is placed here on purpose, never given a walker's default answer by a
/// wildcard (DECISIONS.md D287.3).
[<AutoOpen>]
module internal IdlTypeShape =

    /// `Data`: a type that holds no type, no parameter and no tree. `Parameter`: a type variable.
    /// `Tree`: a node, a bare kind or a tree op. `Element`: a list's, a map's or a set's one type.
    /// `Parts`: a tuple's components, or a keyed map's key and value. `Reference`: a record (`true`)
    /// or a union (`false`), by name, at its arguments. `Hosted`: a hosted slot.
    let (|Data|Parameter|Tree|Element|Parts|Reference|Hosted|) (t: IdlType) =
        match t with
        | TStr
        | TInt
        | TBool
        | TFloat
        | TInt64
        | TDecimal
        | TBytes
        | TTimeOfDay
        | TDuration
        | TEnum _
        | TClosure
        | TFn _
        | TOpaque
        | TJson -> Data
        | TVar v -> Parameter v
        | TNode
        | TKind
        | TOp -> Tree
        | TList inner
        | TMap inner
        | TSet inner -> Element inner
        | TTuple components -> Parts components
        | TKeyedMap(key, value) -> Parts [ key; value ]
        | TRecord(n, args) -> Reference(true, n, args)
        | TUnion(n, args) -> Reference(false, n, args)
        | THosted h -> Hosted h

/// How deep a type expression may nest (Revision 750, DECISIONS.md D316): every entry that walks a type
/// by recursion is safe on a 1 MB stack well past [[limit]], and every entry that takes a vocabulary
/// refuses one past it by name before it walks. A LEVEL is one type in the expression: `int` is one
/// level, `list<int>` two, `map<list<int>>` three. A reference to a named type, a record or a union,
/// is one level whatever its declaration holds, and each argument it applies is a level below it, so
/// `Box<list<int>>` is three. A hosted slot's declared wire form is a type it holds. No VALUE's depth
/// is limited: a list of lists of values nests as deep as its type allows, and a recursive union's
/// values as deep as they are written.
[<RequireQualifiedAccess>]
module TypeDepth =

    /// The most levels a type expression may nest, a declared one or one an instantiation makes by
    /// substituting its arguments (operator ruling, 2026-12-15). Only types generated from a program,
    /// spelled out in full and never named, could reach it.
    [<Literal>]
    let limit = 64

    /// The levels `t` nests, a type variable standing for as many as `bound` gives it: the depth of
    /// the argument an instantiation binds it to, so the answer is the depth of `t` with that argument
    /// substituted, measured without building it. Iterative, so a type of any depth is measured
    /// without exhausting the stack, and each part is measured once by its identity in memory: an
    /// instantiated type shares its parts (a substitution places one argument at every position that
    /// names its parameter), and read as a tree a chain of declarations doubling their argument
    /// (`D1<T> { x: D2<tuple<T, T>> }`) holds a part once per path to it, exponentially many.
    let internal under (bound: string -> int) (t: IdlType) : int =
        let parts (t: IdlType) : IdlType list =
            match t with
            | Data
            | Parameter _
            | Tree -> []
            | Element inner -> [ inner ]
            | Parts parts
            | Reference(_, _, parts) -> parts
            | Hosted h -> Option.toList h.Wire

        let depth =
            System.Collections.Generic.Dictionary<IdlType, int>(HashIdentity.Reference)

        // A part is pushed to be opened, then, once each part it holds is measured, to be measured.
        let work = System.Collections.Generic.Stack<IdlType * bool>()
        work.Push((t, false))

        while work.Count > 0 do
            let t, opened = work.Pop()

            if not (depth.ContainsKey t) then
                if opened then
                    depth[t] <-
                        match t with
                        | Parameter v -> bound v
                        | _ -> 1 + (parts t |> List.fold (fun deepest p -> max deepest depth[p]) 0)
                else
                    work.Push((t, true))

                    for p in parts t do
                        if not (depth.ContainsKey p) then
                            work.Push((p, false))

        depth[t]

    /// The levels the type expression `t` nests ([[TypeDepth]]): a type variable is one level.
    let measure (t: IdlType) : int = under (fun _ -> 1) t

    /// What every refusal of the bound says of the type past it, and its remedy.
    let private beyond: string =
        sprintf
            "nests deeper than %d levels, the limit on a type expression's nesting, where a reference to a named type is one level whatever it names; declare an inner type as a record or a union of its own and name it here"
            limit

    /// The refusal of a type expression past [[limit]], declared at `at` (`kind 'K', field 'x'`) or, where
    /// `instantiation` names one, reached there by substitution.
    let internal refusal (at: string) (instantiation: string option) : string =
        match instantiation with
        | Some spelled -> sprintf "%s: at %s its type %s" at spelled beyond
        | None -> sprintf "%s: its type %s" at beyond

    /// The refusal of a literal declared at `at` that the encoder reads at a type past [[limit]]: `what`
    /// names the literal (`the omit-at-default value`), and `instantiation`, where one does, the
    /// instantiation it is read at.
    let internal literalRefusal (at: string) (what: string) (instantiation: string option) : string =
        match instantiation with
        | Some spelled -> sprintf "%s: at the instantiation %s, %s is read at a type that %s" at spelled what beyond
        | None -> sprintf "%s: %s is read at a type that %s" at what beyond
