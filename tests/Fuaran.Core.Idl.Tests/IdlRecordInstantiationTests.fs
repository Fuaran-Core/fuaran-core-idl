module Fuaran.Core.Tests.IdlRecordInstantiationTests

// ---------------------------------------------------------------------------
// Revision 732 — a parameterised record at its instantiations: what the interpreter writes, reads and
// samples, what the F# backend and the JSON schema emit for one, and the substitution all of them
// share. [[IdlRecordParamsTests]] holds the declaration.
// ---------------------------------------------------------------------------

open Expecto
open Fuaran.Core
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Emit
open Fuaran.Core.Idl.Codegen.Types
open Fuaran.Core.Tests.IdlRecordParamsTests

/// The three positions substitution did not descend before this phase — a tuple's component, a set's
/// element and a keyed map's value — each as a member's declared type naming the parameter `T`, the
/// member's value authored at `T` = string, and the bytes it is written as.
let private positions: (string * IdlType * IdlValue * string) list =
    [ "tuple", TTuple [ TVar "T"; TInt ], VList [ VStr "a"; VInt 1 ], "[\"a\",1]"
      "keyed",
      TKeyedMap(TInt, TVar "T"),
      VList [ VList [ VInt 1; VStr "a" ]; VList [ VInt 2; VStr "b" ] ],
      "[[1,\"a\"],[2,\"b\"]]"
      "set", TSet(TVar "T"), VList [ VStr "a"; VStr "b" ], "[\"a\",\"b\"]" ]

/// A union and a record that each hold their parameter in the named positions: the union one case
/// per position, the record one optional member per position.
let private wider (names: string list) : Idl =
    let held = positions |> List.filter (fun (n, _, _, _) -> List.contains n names)

    vocabulary
        [ kind
              "Holder"
              [ f "union" (TUnion("Held", [ TStr ])) Optional
                f "record" (TRecord("HeldRecord", [ TStr ])) Optional ] ]
        [ union "Held" [ "T" ] [ for n, t, _, _ in held -> case n [ f "it" t Required ] ] ]
        [ record "HeldRecord" [ "T" ] [ for n, t, _, _ in held -> f n t Optional ] ]

let private everyPosition = wider [ "tuple"; "keyed"; "set" ]

/// `text` reads back and writes the same bytes.
let private roundTrips (idl: Idl) (text: string) : unit =
    Expect.equal (Decode.decode idl text |> Result.bind (Encode.encode idl)) (Ok text) "reads back to the same bytes"

[<Tests>]
let substitution =
    testList
        "Revision 732 — substitution descends a tuple, a set and a keyed map"
        [ testCase "the one shared body replaces a variable in each position, at any depth" (fun _ ->
              let subst = Map.ofList [ "T", TStr; "U", TInt ]

              for declared, expected in
                  [ TTuple [ TVar "T"; TInt; TVar "U" ], TTuple [ TStr; TInt; TInt ]
                    TSet(TVar "U"), TSet TInt
                    TKeyedMap(TVar "U", TVar "T"), TKeyedMap(TInt, TStr)
                    TList(TTuple [ TVar "T"; TSet(TTuple [ TVar "U"; TBool ]) ]),
                    TList(TTuple [ TStr; TSet(TTuple [ TInt; TBool ]) ])
                    TRecord("Box", [ TKeyedMap(TInt, TTuple [ TVar "T"; TVar "U" ]) ]),
                    TRecord("Box", [ TKeyedMap(TInt, TTuple [ TStr; TInt ]) ]) ] do
                  Expect.equal (TypeParams.substitute subst declared) expected (sprintf "%A" declared))

          testCase
              "a union case holding its parameter in each position encodes and decodes at its instantiation"
              (fun _ ->
                  for name, _, value, wire in positions do
                      let authored = VNode("n", "Holder", [ "union", VUnion(name, [ "it", value ]) ])

                      match Encode.encode everyPosition authored with
                      | Ok text ->
                          Expect.stringContains text (sprintf "\"it\":%s" wire) (sprintf "%s: the member's bytes" name)
                          roundTrips everyPosition text
                      | Error e -> failtestf "%s: %s" name e)

          testCase "a record holding its parameter in each position encodes and decodes at its instantiation" (fun _ ->
              for name, _, value, wire in positions do
                  let authored = VNode("n", "Holder", [ "record", VRecord [ name, value ] ])

                  match Encode.encode everyPosition authored with
                  | Ok text ->
                      Expect.stringContains
                          text
                          (sprintf "\"%s\":%s" name wire)
                          (sprintf "%s: the member's bytes" name)

                      roundTrips everyPosition text
                  | Error e -> failtestf "%s: %s" name e)

          testCase "the declaration check admits a variable where an instantiation can order nothing by it" (fun _ ->
              // A tuple's component and a keyed map's value take any type. A set's element and a
              // keyed map's key must be ORDERABLE, which a variable is not (its order would depend on
              // the instantiation), so the check refuses those two by name for a union and a record
              // alike; the interpreter, handed the declaration unchecked, still reads them above.
              Expect.isEmpty
                  (Declare.errors (wider [ "tuple"; "keyed" ]))
                  "a tuple's component and a keyed map's value"

              let refused = Declare.errors (wider [ "set" ]) |> List.map _.Detail

              Expect.equal (List.length refused) 2 "the union's case and the record's member"

              for detail in refused do
                  Expect.stringContains detail "a set's element type must be orderable" "by name") ]

// ---------------------------------------------------------------------------
// The interpreter: [[Encode]], [[Decode]] and [[Sample]] read a record reference's binding as they
// read a union reference's, over [[IdlRecordParamsTests.boxed]].
// ---------------------------------------------------------------------------

/// One `Holder` with every instantiation the vocabulary names in it: `Box<string>` with each of its
/// members, `Pair<int, Box<bool>>` (a record applied to a record), and the given `Binding<float>`.
let private holder (binding: IdlValue) : IdlValue =
    VNode(
        "n",
        "Holder",
        [ "box",
          VRecord
              [ "value", VStr "x"
                "more", VList [ VStr "y" ]
                "maybe", VUnion("Just", [ "it", VStr "z" ]) ]
          "pair", VRecord [ "left", VInt 1; "right", VRecord [ "value", VBool true ] ]
          "binding", binding ]
    )

let private boxAndPair =
    "\"box\":{\"maybe\":{\"$type\":\"Just\",\"it\":\"z\"},\"more\":[\"y\"],\"value\":\"x\"},\"pair\":{\"left\":1,\"right\":{\"value\":true}}}}"

/// Each case of `Binding<float>` and the bytes its `Holder` is written as.
let private holders: (string * IdlValue * string) list =
    [ "a parameter held bare",
      VUnion("Static", [ "value", VFloat 2.5 ]),
      "{\"id\":\"n\",\"kind\":{\"$type\":\"Holder\",\"binding\":{\"$type\":\"Static\",\"value\":2.5},"
      + boxAndPair
      "an inline record held by a parameterised case, its members on the case's object",
      VUnion("Local", [ "payload", VRecord [ "initial", VFloat 2.5; "key", VStr "k" ] ]),
      "{\"id\":\"n\",\"kind\":{\"$type\":\"Holder\",\"binding\":{\"$type\":\"Local\",\"initial\":2.5,\"key\":\"k\"},"
      + boxAndPair
      "a record held by a parameterised case, applied to the case's parameter",
      VUnion("Boxed", [ "box", VRecord [ "value", VFloat 2.5; "more", VList [ VFloat 1.0; VInt 3 ] ] ]),
      "{\"id\":\"n\",\"kind\":{\"$type\":\"Holder\",\"binding\":{\"$type\":\"Boxed\",\"box\":{\"more\":[1,3],\"value\":2.5}},"
      + boxAndPair ]

let private box (args: IdlType list) : IdlType = TRecord("Box", args)

/// A vocabulary whose one kind beside the leaf requires a node behind `Box<node>`.
let private nested: Idl =
    { boxed with
        Kinds = [ kind "Wrap" [ f "inner" (box [ TNode ]) Required ]; kind "Leaf" [] ] }

/// How many `Wrap`s deep a sampled value goes.
let rec private wraps (v: IdlValue) : int =
    let deepest (fields: (string * IdlValue) list) =
        fields |> List.map (snd >> wraps) |> List.fold max 0

    match v with
    | VNode(_, "Wrap", fields) -> 1 + deepest fields
    | VNode(_, _, fields)
    | VRecord fields
    | VUnion(_, fields) -> deepest fields
    | VList items -> items |> List.map wraps |> List.fold max 0
    | _ -> 0

/// `Hold<T>`, a record, and `Held<T>`, a union, each holding its parameter in a required member;
/// `Alt<T>`, a union with no nullary case, one of whose cases holds `Alt<node>`.
let private heldRecords = [ record "Hold" [ "T" ] [ f "item" (TVar "T") Required ] ]

let private heldUnions =
    [ union "Held" [ "T" ] [ case "C" [ f "item" (TVar "T") Required ] ]
      union
          "Alt"
          [ "T" ]
          [ case "A" [ f "x" (TVar "T") Required ]
            case "B" [ f "y" (TUnion("Alt", [ TNode ])) Required ] ] ]

/// A node nested in those, a declaration applied to an instantiation of itself in each; and
/// `Alt<int>`, whose case reaches a node through the argument of a reference to `Alt` itself.
let private nests: (string * IdlType) list =
    let hold t = TRecord("Hold", [ t ])
    let held t = TUnion("Held", [ t ])

    [ "Hold<Hold<node>>", hold (hold TNode)
      "Held<Held<node>>", held (held TNode)
      "Hold<Hold<Hold<node>>>", hold (hold (hold TNode))
      "Hold<Held<Hold<node>>>", hold (held (hold TNode))
      "Held<Hold<Held<node>>>", held (hold (held TNode))
      "Hold<list<Hold<node>>>", hold (TList(hold TNode))
      "Alt<int>", TUnion("Alt", [ TInt ]) ]

[<Tests>]
let interpreter =
    testList
        "Revision 732 — the interpreter reads a record reference's binding"
        [ testCase "a parameterised record is written at each instantiation, and reads back" (fun _ ->
              Expect.isEmpty (Declare.errors boxed) "the vocabulary is well-formed"

              for what, binding, bytes in holders do
                  Expect.equal (Encode.encode boxed (holder binding)) (Ok bytes) what
                  roundTrips boxed bytes
                  Expect.isOk (Decode.decodeStrictDetailed boxed bytes) (what + ": under the strict reading"))

          testCase "a member is held to the argument its instantiation binds, not to another's" (fun _ ->
              // `Box<string>` and `Box<bool>` are one declaration: what `value` admits is the
              // reference's to say.
              for args, good, bad in [ [ TStr ], JStr "x", JBool true; [ TBool ], JBool true, JStr "x" ] do
                  Expect.isOk
                      (Decode.value boxed (box args) (JObj [ "value", good ]))
                      (sprintf "%A admits its own" args)

                  match Decode.valueDetailed boxed (box args) (JObj [ "value", bad ]) with
                  | Error e ->
                      Expect.equal e.Code DecodeCode.WrongKind (sprintf "%A refuses the other's" args)
                      Expect.equal e.Path [ PathSegment.Key "value" ] "at the member"
                  | Ok v -> failtestf "%A read %A" args v

              match Encode.encode boxed (holder (VUnion("Boxed", [ "box", VRecord [ "value", VStr "x" ] ]))) with
              | Error e ->
                  Expect.stringContains e "does not match IDL type" "the encoder refuses a string at Box<float>"
              | Ok text -> failtestf "encoded %s" text

              // A parameter passed down two levels: `Box<T>.maybe` is `Maybe<T>`.
              let just (it: JVal) =
                  JObj [ "value", JInt 1; "maybe", JObj [ "$type", JStr "Just"; "it", it ] ]

              Expect.isOk
                  (Decode.value boxed (box [ TInt ]) (just (JInt 2)))
                  "the union a member applies takes the record's argument"

              Expect.isError (Decode.value boxed (box [ TInt ]) (just (JStr "2"))) "and refuses another type there")

          testCase "the strict reading names an inline parameterised record's members on its holder" (fun _ ->
              let _, _, bytes = holders[1]

              match
                  Decode.decodeStrictDetailed boxed (bytes.Replace("\"key\":\"k\"", "\"key\":\"k\",\"stray\":1"))
              with
              | Error e -> Expect.equal e.Code DecodeCode.UndeclaredMember "a member the record does not declare"
              | Ok v -> failtestf "read %A" v)

          testCase "a wrong argument count is refused in the words a union's is" (fun _ ->
              // The declaration check refuses both; the interpreter is handed an `Idl` value, not a
              // declaration that was checked, and refuses the reference where it reads the value.
              let asUnion (s: string) =
                  s.Replace("record 'Box'", "union 'Maybe'")

              let recordAt, unionAt = box [], TUnion("Maybe", [])

              let one (t: IdlType) =
                  { boxed with
                      Kinds = [ kind "One" [ f "it" t Required ] ] }

              match
                  Encode.encode (one recordAt) (VNode("n", "One", [ "it", VRecord [ "value", VStr "x" ] ])),
                  Encode.encode (one unionAt) (VNode("n", "One", [ "it", VUnion("Nothing", []) ]))
              with
              | Error r, Error u ->
                  Expect.equal r "record 'Box' given 0 type args, expects 1" "the encoder's sentence"
                  Expect.equal (asUnion r) u "is the union's"
              | other -> failtestf "encoded: %A" other

              match
                  Decode.valueDetailed boxed recordAt (JObj [ "value", JStr "x" ]),
                  Decode.valueDetailed boxed unionAt (JObj [ "$type", JStr "Nothing" ])
              with
              | Error r, Error u ->
                  Expect.equal r.Code DecodeCode.SchemaFault "the decoder's code"

                  Expect.equal
                      (asUnion r.Expected, asUnion r.Message, r.Path)
                      (u.Expected, u.Message, u.Path)
                      "is the union's"
              | other -> failtestf "decoded: %A" other

              match
                  Sample.trySampleNodes (one recordAt) [ "One" ] 1 1, Sample.trySampleNodes (one unionAt) [ "One" ] 1 1
              with
              | Error r, Error u ->
                  Expect.equal (asUnion r.At, r.Reason) (u.At, u.Reason) "the sampler's refusal is the union's"
              | other -> failtestf "sampled: %A" other

              // Arguments applied to a record that declares none.
              let plain =
                  { boxed with
                      Records = boxed.Records @ [ record "Plain" [] [ f "w" TInt Required ] ] }

              match Decode.value plain (TRecord("Plain", [ TStr ])) (JObj [ "w", JInt 1 ]) with
              | Error e -> Expect.stringContains e "1 type args for record 'Plain'" "refused, naming the record"
              | Ok v -> failtestf "read %A" v)

          testCase "the sampler draws each instantiation at its arguments" (fun _ ->
              match Sample.trySampleNodes boxed [ "Holder" ] 732 200 with
              | Error fault -> failtestf "%s" fault.Describe
              | Ok drawn ->
                  for v in drawn do
                      match Encode.encode boxed v with
                      | Ok text -> roundTrips boxed text
                      | Error e -> failtestf "a drawn value does not encode: %s (%A)" e v

                  let cases =
                      drawn
                      |> List.choose (function
                          | VNode(_, _, fields) ->
                              fields
                              |> List.tryPick (function
                                  | "binding", VUnion(tag, _) -> Some tag
                                  | _ -> None)
                          | _ -> None)
                      |> List.distinct
                      |> List.sort

                  Expect.equal cases [ "Boxed"; "Local"; "Static" ] "every case that holds a record is drawn")

          testCase "the depth floor reads a record's arguments, as it reads a union's" (fun _ ->
              // `Wrap` requires a node behind `Box<node>`, so it is no leaf: at the floor the sampler
              // draws `Leaf`. Read as declared alone, `Box`'s member is a variable that reaches
              // nothing, `Wrap` passes for a leaf, and the nesting is bounded only by chance.
              match Sample.trySampleNodes nested [ "Wrap" ] 732 400 with
              | Error fault -> failtestf "%s" fault.Describe
              | Ok drawn ->
                  Expect.equal
                      (drawn |> List.map wraps |> List.distinct |> List.sort)
                      [ 1; 2 ]
                      "a drawn Wrap holds a Leaf, or one more Wrap above the floor, and never a third")

          testCase "the depth floor reads an argument that names the declaration it is the argument of" (fun _ ->
              // `Box<Box<node>>` reaches a node through the inner `Box`'s argument. Read with the
              // outer `Box` already entered, the inner one passes for a declaration cycle and reaches
              // nothing: the floor then took the member for a leaf, and the draw ended in "it has no
              // finite value" (seeds 10 and 56 of these, at the record; 18 at the union).
              let floors =
                  [ for what, nest in nests do
                        "only kind, optional: " + what,
                        vocabulary [ kind "K" [ f "t" nest Optional ] ] heldUnions heldRecords

                        "required, beside a leaf: " + what,
                        vocabulary [ kind "K" [ f "t" nest Required ]; kind "L" [] ] heldUnions heldRecords ]

              for what, idl in floors do
                  Expect.isEmpty (Declare.errors idl) (what + ": well-formed")
                  let tags = idl.Kinds |> List.map _.Tag

                  for seed in 1..400 do
                      match Sample.trySampleNodes idl tags seed 20 with
                      | Ok drawn ->
                          for v in drawn do
                              match Encode.encode idl v with
                              | Ok text -> roundTrips idl text
                              | Error e -> failtestf "%s, seed %d: a drawn value does not encode: %s" what seed e
                      | Error fault -> failtestf "%s, seed %d: %s" what seed fault.Describe)

          testCase "the sampler refuses a variable no record or union binds, saying so" (fun _ ->
              // `X` is not `Box`'s parameter: the declaration check refuses it, and the sampler,
              // handed it anyway, names it in a sentence that is true of a record.
              let idl =
                  vocabulary
                      [ kind "K" [ f "b" (TRecord("Box", [ TInt ])) Required ] ]
                      []
                      [ record "Box" [ "T" ] [ f "item" (TVar "X") Required ] ]

              Expect.isNonEmpty (Declare.errors idl) "the declaration check refuses it"

              match Sample.trySampleNodes idl [ "K" ] 732 1 with
              | Error fault ->
                  Expect.equal
                      (fault.At, fault.Reason)
                      ("type variable 'X'", "it is not bound by an enclosing union or record instantiation")
                      "the variable, and why"
              | Ok drawn -> failtestf "sampled %A" drawn) ]

// ---------------------------------------------------------------------------
// The fixture vocabulary ([[ParameterisedRecordsIdl]]): a parameterised record in every position,
// read and written by the interpreter.
// ---------------------------------------------------------------------------

[<Tests>]
let fixture =
    testList
        "Revision 732 — the parameterised-records vocabulary, on the interpreter"
        [ testCase "the vocabulary is well-formed, and each of its documents is written and read back" (fun _ ->
              let idl = ParameterisedRecordsIdl.idl

              Expect.isEmpty (Declare.errors idl) "well-formed"

              for what, authored, bytes in ParameterisedRecordsIdl.documents do
                  Expect.equal (Encode.encode idl authored) (Ok bytes) what
                  roundTrips idl bytes
                  Expect.isOk (Decode.decodeStrictDetailed idl bytes) (what + ": under the strict reading"))

          testCase "every drawn document is written, and reads back to the same bytes" (fun _ ->
              let idl = ParameterisedRecordsIdl.idl

              match Sample.trySampleNodes idl ParameterisedRecordsIdl.kindTags 732 600 with
              | Error fault -> failtestf "%s" fault.Describe
              | Ok drawn ->
                  for v in drawn do
                      match Encode.encode idl v with
                      | Ok text ->
                          roundTrips idl text
                          Expect.isOk (Decode.decodeStrictDetailed idl text) "under the strict reading"
                      | Error e -> failtestf "a drawn value does not encode: %s (%A)" e v) ]

// ---------------------------------------------------------------------------
// Revision 746 — a presence-keyed union is never generic, so its case's fields are read at no
// instantiation: the strict reading's case pick walks closed types. This pins the reason, the
// declaration check's refusal (Revision 474), so the walk cannot meet a variable without this failing.
// ---------------------------------------------------------------------------

/// `boxed` with a presence-keyed union `Pick` declaring `pars`, its case `A` holding `a` at `at`.
let private withPick (pars: string list) (at: IdlType) : Idl =
    let pick =
        { union "Pick" pars [ case "A" [ f "a" at Required ]; case "B" [ f "b" TStr Required ] ] with
            Discrimination =
                UnionDiscrimination.ByPresence
                    [ { Case = "A"
                        Key = "a"
                        Synthesised = [] }
                      { Case = "B"
                        Key = "b"
                        Synthesised = [] } ] }

    { boxed with
        Unions = boxed.Unions @ [ pick ] }

[<Tests>]
let keyedClosed =
    testList
        "Revision 746 — a presence-keyed union declares no parameter"
        [ testCase
              "the declaration check refuses a generic presence-keyed union, and an unbound variable in one"
              (fun _ ->
                  let at = [ PathSegment.Key "unions"; PathSegment.Index(List.length boxed.Unions) ]

                  Expect.isEmpty (Declare.errors (withPick [] (TRecord("Box", [ TStr ])))) "the closed control"

                  Expect.equal
                      (Declare.errors (withPick [ "T" ] (TVar "T"))
                       |> List.map (fun e -> e.At, e.Detail))
                      [ at @ [ PathSegment.Key "params" ],
                        "union 'Pick': a presence-keyed union takes no type parameter" ]
                      "a parameter, refused at it"

                  match Declare.errors (withPick [] (TVar "T")) with
                  | [ e ] ->
                      Expect.stringContains e.Detail "type variable 'T' is not a parameter" "an unbound variable"
                  | other -> failtestf "the declaration check answered %A" other) ]

// ---------------------------------------------------------------------------
// Revision 748 — a fold over a self-recursive union visits every value a record holds, however the
// record recurses: each record instantiation holding the union is folded by a function of its own,
// so the recursion is in the emitted code, a member is read off the record its value is, and a
// record many paths reach is emitted once. Each host is run: the F# module under `dotnet fsi`, the
// TypeScript module under node.
// ---------------------------------------------------------------------------

let private tree = TUnion("Tree", [])

/// `Tree` holds itself through `Chain { head: Tree; tail: Chain? }`.
let private chained: Idl =
    vocabulary
        [ kind "K" [ f "tree" tree Required ] ]
        [ union
              "Tree"
              []
              [ case "Leaf" [ f "n" TInt Required ]
                case "Node" [ f "chain" (TRecord("Chain", [])) Required ] ] ]
        [ record "Chain" [] [ f "head" tree Required; f "tail" (TRecord("Chain", [])) Optional ] ]

/// `Tree` holds `Kid { child: Tree }` in a list, and `Other`, declared after it, holds `child` at `int`.
let private clashing: Idl =
    vocabulary
        [ kind "K" [ f "tree" tree Required; f "other" (TRecord("Other", [])) Required ] ]
        [ union
              "Tree"
              []
              [ case "Leaf" [ f "n" TInt Required ]
                case "Branch" [ f "kids" (TList(TRecord("Kid", []))) Required ] ] ]
        [ record "Kid" [] [ f "child" tree Required ]
          record "Other" [] [ f "child" TInt Required ] ]

/// The diamond of depth `n`: `Rk { a: R(k+1); b: R(k+1) }` for k < n, and `Rn { t: Tree? }`.
let private diamond (n: int) : Idl =
    vocabulary
        [ kind "K" [ f "tree" tree Required ] ]
        [ union
              "Tree"
              []
              [ case "Leaf" [ f "n" TInt Required ]
                case "Branch" [ f "r" (TRecord("R0", [])) Required ] ] ]
        [ for i in 0..n ->
              if i = n then
                  record (sprintf "R%d" i) [] [ f "t" tree Optional ]
              else
                  let next = TRecord(sprintf "R%d" (i + 1), [])
                  record (sprintf "R%d" i) [] [ f "a" next Required; f "b" next Required ] ]

/// The fold over `Tree`, emitted by each host.
let private folds (idl: Idl) : (string * Result<string, CodegenError>) list =
    [ "F#", Gen.fsharpModuleDerived GenSupport.Empty [ Derivation.Fold "Tree" ] "Probe" (checkedOf idl) [ "K" ]
      "TypeScript", Gen.typescriptModuleDerived [ Derivation.Fold "Tree" ] (checkedOf idl) [ "K" ] ]

/// The `count …` lines the F# module answers with `body` appended, under `dotnet fsi`.
let private runFSharp (idl: Idl) (body: string) : string list =
    let moduleText = IdlDeriveTests.Projected.emitted (snd (List.head (folds idl)))

    match IdlDeriveTests.Projected.runFsi (IdlDeriveTests.Projected.scriptOf "Probe" moduleText body) with
    | None -> skiptest "dotnet not on PATH - the generated fold's run is skipped"
    | Some(code, out, err) ->
        Expect.equal code 0 (sprintf "the generated F# module compiles and runs: %s" err)

        out.Replace("\r\n", "\n").Split('\n')
        |> Array.filter (fun l -> l.StartsWith "count ")
        |> List.ofArray

/// The `count …` lines the TypeScript module answers with `harness` appended, under node.
let private runTypeScript (idl: Idl) (harness: string) : string list =
    let moduleText = IdlDeriveTests.Projected.emitted (snd (List.last (folds idl)))

    match IdlDeriveTests.runTsModule moduleText harness with
    | None -> skiptest "node not on PATH - the generated fold's run is skipped"
    | Some lines -> lines |> List.filter (fun l -> l.StartsWith "count ")

/// `work`'s answer, or a failed test where it has not answered in `seconds` (a backstop only: what
/// a test pins is a count).
let private within (seconds: float) (what: string) (work: unit -> 'a) : 'a =
    let task = System.Threading.Tasks.Task.Run(fun () -> work ())

    if task.Wait(System.TimeSpan.FromSeconds seconds) then
        task.Result
    else
        failtestf "%s did not answer in %.0f s" what seconds

let private chainFSharp =
    """
let rec link (trees: Tree list) : Chain =
    match trees with
    | [ t ] -> { Head = t; Tail = None }
    | t :: rest -> { Head = t; Tail = Some(link rest) }
    | [] -> failwith "no tree"
let count (v: Tree) = Tree.fold (fun s _ -> s + 1) 0 v
let three = Tree.Node(link [ Tree.Leaf 1; Tree.Leaf 2; Tree.Leaf 3 ])
printfn "count three %d" (count three)
printfn "count ten %d" (count (Tree.Node(link [ for i in 1..10 -> if i = 5 then three else Tree.Leaf i ])))
printfn "count long %d" (count (Tree.Node(link [ for i in 1..500 -> Tree.Leaf i ])))
printfn "count order %s" (Tree.fold (fun acc t -> acc @ [ (match t with Tree.Leaf n -> string n | _ -> "N") ]) [] three |> String.concat ",")
"""

let private chainTypeScript =
    """
const leaf = (n) => ({ $type: 'Leaf', n });
const link = (ts) => ts.length === 1 ? { head: ts[0] } : { head: ts[0], tail: link(ts.slice(1)) };
const count = (v) => Tree$.fold((s) => s + 1, 0, v);
const three = { $type: 'Node', chain: link([leaf(1), leaf(2), leaf(3)]) };
console.log('count three ' + count(three));
console.log('count ten ' + count({ $type: 'Node', chain: link([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map((i) => i === 5 ? three : leaf(i))) }));
console.log('count long ' + count({ $type: 'Node', chain: link(Array.from({ length: 500 }, (_, i) => leaf(i + 1))) }));
console.log('count order ' + Tree$.fold((acc, t) => [...acc, t.$type === 'Leaf' ? String(t.n) : 'N'], [], three).join(','));
"""

let private clashFSharp =
    """
let other: Other = { Child = 7 }
let v = Tree.Branch [ ({ Child = Tree.Leaf 1 }: Kid); ({ Child = Tree.Branch [ ({ Child = Tree.Leaf 2 }: Kid) ] }: Kid) ]
printfn "count clash %d" (Tree.fold (fun s _ -> s + 1) 0 v)
"""

let private clashTypeScript =
    """
const v = { $type: 'Branch', kids: [ { child: { $type: 'Leaf', n: 1 } }, { child: { $type: 'Branch', kids: [ { child: { $type: 'Leaf', n: 2 } } ] } } ] };
console.log('count clash ' + Tree$.fold((s) => s + 1, 0, v));
"""

/// A value of the depth-`n` diamond whose every `Rk` holds one `R(k+1)` twice, `Rn` a leaf: 2^n leaves.
let private diamondFSharp (n: int) =
    [ yield sprintf "let r%d: R%d = { T = Some(Tree.Leaf 1) }" n n
      for k in n - 1 .. -1 .. 0 do
          yield sprintf "let r%d: R%d = { A = r%d; B = r%d }" k k (k + 1) (k + 1)
      yield "printfn \"count values %d\" (Tree.fold (fun s _ -> s + 1) 0 (Tree.Branch r0))" ]
    |> String.concat "\n"

let private diamondTypeScript (n: int) =
    sprintf
        "let r = { t: { $type: 'Leaf', n: 1 } };\nfor (let k = 0; k < %d; k++) r = { a: r, b: r };\nconsole.log('count values ' + Tree$.fold((s) => s + 1, 0, { $type: 'Branch', r }));"
        n

[<Tests>]
let recursiveFold =
    testList
        "Revision 748 — a fold visits every value a recursive record holds"
        [ testCase "a chain of records counts every value it holds, on both hosts" (fun _ ->
              let expected =
                  [ "count three 4"; "count ten 14"; "count long 501"; "count order N,1,2,3" ]

              Expect.equal (runFSharp chained chainFSharp) expected "F#: the tail is walked to its end"
              Expect.equal (runTypeScript chained chainTypeScript) expected "TypeScript: the tail is walked to its end")

          testCase "a member is read off the record its value is, where a later record declares its label" (fun _ ->
              Expect.equal (runFSharp clashing clashFSharp) [ "count clash 4" ] "F#: compiles, and counts every value"

              Expect.equal
                  (runTypeScript clashing clashTypeScript)
                  [ "count clash 4" ]
                  "TypeScript: counts every value")

          testCase "a diamond of records emits one function per record, its text linear in the records" (fun _ ->
              let emitted =
                  within 60.0 "the diamonds' folds" (fun () ->
                      [ for n in [ 20; 30; 40 ] ->
                            n,
                            folds (diamond n)
                            |> List.map (fun (host, r) -> host, IdlDeriveTests.Projected.emitted r) ])

              for host, prefix in [ "F#", "    and private __fold_R"; "TypeScript", "const __fold$Tree$R" ] do
                  let text (n: int) =
                      emitted |> List.find (fst >> (=) n) |> snd |> List.find (fst >> (=) host) |> snd

                  for n in [ 20; 30; 40 ] do
                      Expect.equal
                          ((text n).Split('\n')
                           |> Array.filter (fun l -> l.StartsWith prefix)
                           |> Array.length)
                          (n + 1)
                          (sprintf "%s, depth %d: one function per record" host n)

                  Expect.equal
                      ((text 40).Length - (text 30).Length)
                      ((text 30).Length - (text 20).Length)
                      (host + ": ten records more cost the same text, whichever ten"))

          testCase "the emitted fold makes one folder call per value a diamond holds, on both hosts" (fun _ ->
              Expect.equal
                  (runFSharp (diamond 10) (diamondFSharp 10))
                  [ "count values 1025" ]
                  "F#: 2^10 leaves and the root"

              Expect.equal (runTypeScript (diamond 10) (diamondTypeScript 10)) [ "count values 1025" ] "TypeScript") ]
