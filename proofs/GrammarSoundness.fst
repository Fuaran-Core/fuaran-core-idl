(*
   GrammarSoundness — mechanised soundness of the bounded-depth constrained-decoding grammar
   compiler (`Fuaran.Core.Idl.Grammar`) against `WireDecode` and `Limits` on the Custard proof kit.

   WHAT IS MODELLED AND PROVED.

     1. An independent IDL schema and `WireDecode`-combinator decoder (`idl_type`, `idl_vocab`,
        `wire_decode`) over `WireDecode.jval num flt`, reading object members by key lookup
        (`WireDecode.find_field`), dispatching tagged unions on the vocabulary's discriminator,
        checking enum membership (`ListAlgebra.mem`), and walking arrays structurally on
        `WireDecode.jsize`.

     2. The bounded-depth constrained-decoding grammar compiler (`compile_type`, `compile_grammar`)
        and its ordered closed-object structural recognizer (`grammar_accepts`), unfolding
        recursive `TNodeRef` cycles up to depth `d <= Limits.max_node_depth` (`24`), narrowing
        runtime symbol slots (`TSymbol slot`) against a caller-supplied `symbol_table`, pruning
        uninhabitable union arms and optional fields, and enforcing canonical member order
        with zero extra or duplicate keys.

     3. `grammar_accepts_implies_wire_decode_ok`: for every well-formed vocabulary, every depth
        cap `1 <= d <= Limits.max_node_depth`, every runtime symbol table `sym`, every well-formed
        type `ty`, and every `el: jval num flt`, if `grammar_accepts (compile_grammar d sym vocab ty) el`
        holds, then `wire_decode to_flt vocab ty el` returns `Ok v`, `val_node_depth v <= d`, and
        every symbol slot inside `v` belongs to `sym`.

     4. `symbol_binding_soundness`: constraining `TSymbol slot` by `sym` admits zero inhabitants
        when `lookup_symbols slot sym == []` (`compile_type` reduces to `GEmpty`), and every
        accepted `el` when populated is `JStr s` with `ListAlgebra.mem s (lookup_symbols slot sym)`.

     5. `twins` + `assert_norm (twins_hold twins == true)`: concrete normalisation witnesses
        evaluating bounded-depth acceptance/rejection, symbol narrowing, empty-table pruning,
        and canonical field-order enforcement against `wire_decode`.

   Apache-2.0, like everything beside it.
*)
module GrammarSoundness

open Twin
open Limits
open ListAlgebra
open WireDecode

#set-options "--ext context_pruning"

(* ======================================================================================
   1. IDL vocabulary model and decoded value representation
   ====================================================================================== *)

type idl_type =
  | TStr        : idl_type
  | TInt        : idl_type
  | TBool       : idl_type
  | TFloat      : idl_type
  | TEnum       : cases:list string -> idl_type
  | TSymbol     : slot:string -> idl_type
  | TList       : item:idl_type -> idl_type
  | TRecord     : fields:list idl_field -> idl_type
  | TTagged     : disc:string -> cases:list idl_case -> idl_type
  | TNodeRef    : idl_type

and idl_field =
  | MkField : fname:string -> ftype:idl_type -> frequired:bool -> idl_field

and idl_case =
  | MkCase  : ctag:string -> cfields:list idl_field -> idl_case

type idl_vocab = {
  vdisc : string;
  vroot : list idl_case;
}

type idl_val (num flt: eqtype) =
  | VStr    : s:string -> idl_val num flt
  | VInt    : i:num -> idl_val num flt
  | VBool   : b:bool -> idl_val num flt
  | VFloat  : f:flt -> idl_val num flt
  | VList   : xs:list (idl_val num flt) -> idl_val num flt
  | VRecord : fs:list (string & option (idl_val num flt)) -> idl_val num flt
  | VTagged : tag:string -> fs:list (string & option (idl_val num flt)) -> idl_val num flt
  | VNode   : tag:string -> fs:list (string & option (idl_val num flt)) -> idl_val num flt

let rec tsize (t: idl_type) : Tot pos =
  match t with
  | TList item -> 1 + tsize item
  | TRecord fs -> 1 + ftsize fs
  | TTagged _ cs -> 1 + ctsize cs
  | _ -> 1

and ftsize (fs: list idl_field) : Tot nat =
  match fs with
  | [] -> 0
  | MkField _ ft _ :: rest -> 1 + tsize ft + ftsize rest

and ctsize (cs: list idl_case) : Tot nat =
  match cs with
  | [] -> 0
  | MkCase _ cfs :: rest -> 1 + ftsize cfs + ctsize rest

let rec field_names (fs: list idl_field) : Tot (list string) =
  match fs with
  | [] -> []
  | MkField n _ _ :: rest -> n :: field_names rest

let rec case_tags (cs: list idl_case) : Tot (list string) =
  match cs with
  | [] -> []
  | MkCase tag _ :: rest -> tag :: case_tags rest

let rec wf_type (t: idl_type) : Tot bool (decreases (tsize t)) =
  match t with
  | TList item -> wf_type item
  | TRecord fs -> distinct (field_names fs) && wf_fields fs
  | TTagged disc cs -> distinct (case_tags cs) && wf_cases disc cs
  | _ -> true

and wf_fields (fs: list idl_field) : Tot bool (decreases (ftsize fs)) =
  match fs with
  | [] -> true
  | MkField _ ft _ :: rest -> wf_type ft && wf_fields rest

and wf_cases (disc: string) (cs: list idl_case) : Tot bool (decreases (ctsize cs)) =
  match cs with
  | [] -> true
  | MkCase _ cfs :: rest ->
    not (mem disc (field_names cfs)) &&
    distinct (field_names cfs) &&
    wf_fields cfs &&
    wf_cases disc rest

let wf_vocab (v: idl_vocab) : Tot bool =
  distinct (case_tags v.vroot) && wf_cases v.vdisc v.vroot

(* ======================================================================================
   2. Schema-driven wire decoder built over `WireDecode` combinators
   ====================================================================================== *)

let rec find_case (tag: string) (cs: list idl_case)
  : Tot (r: option (list idl_field) { Some? r ==> ftsize (Some?.v r) < ctsize cs }) (decreases cs) =
  match cs with
  | [] -> None
  | MkCase ctag cfs :: rest ->
    if ctag = tag then Some cfs else find_case tag rest

let rec wire_decode (#num #flt: eqtype) (to_flt: num -> flt) (v: idl_vocab) (t: idl_type) (el: jval num flt)
  : Tot (outcome (idl_val num flt)) (decreases %[(jsize el <: nat); (tsize t <: nat); (1 <: nat); (0 <: nat)]) =
  match t with
  | TStr ->
    bind (as_string el) (fun s -> Ok (VStr s))
  | TSymbol _ ->
    bind (as_string el) (fun s -> Ok (VStr s))
  | TInt ->
    bind (as_int el) (fun i -> Ok (VInt i))
  | TBool ->
    bind (as_bool el) (fun b -> Ok (VBool b))
  | TFloat ->
    bind (as_float to_flt el) (fun f -> Ok (VFloat f))
  | TEnum cases ->
    bind (as_string el) (fun s ->
      if mem s cases then Ok (VStr s) else Error ("unknown enum case: " ^ s))
  | TList item ->
    (match el with
     | JArr xs -> bind (wire_decode_list to_flt v item xs) (fun vs -> Ok (VList vs))
     | other -> Error ("expected array, got " ^ kind_name other))
  | TRecord fs ->
    (match el with
     | JObj jfs -> bind (wire_decode_fields to_flt v fs jfs) (fun dfs -> Ok (VRecord dfs))
     | other -> Error ("expected object, got " ^ kind_name other))
  | TTagged disc cs ->
    (match el with
     | JObj jfs ->
       bind (find_field disc jfs) (fun tag_jv ->
         bind (as_string tag_jv) (fun tag ->
           match find_case tag cs with
           | None -> Error ("unknown tag: " ^ tag)
           | Some cfs ->
             bind (wire_decode_fields to_flt v cfs jfs) (fun dfs -> Ok (VTagged tag dfs))))
     | other -> Error ("expected object, got " ^ kind_name other))
  | TNodeRef ->
    (match el with
     | JObj jfs ->
       bind (find_field v.vdisc jfs) (fun tag_jv ->
         bind (as_string tag_jv) (fun tag ->
           match find_case tag v.vroot with
           | None -> Error ("unknown node tag: " ^ tag)
           | Some cfs ->
             bind (wire_decode_node_fields to_flt v cfs jfs) (fun dfs -> Ok (VNode tag dfs))))
     | other -> Error ("expected object, got " ^ kind_name other))

and wire_decode_list (#num #flt: eqtype) (to_flt: num -> flt) (v: idl_vocab) (item: idl_type) (xs: list (jval num flt))
  : Tot (outcome (list (idl_val num flt))) (decreases %[((1 + jsizes xs) <: nat); (tsize item <: nat); (0 <: nat); (len xs <: nat)]) =
  match xs with
  | [] -> Ok []
  | x :: rest ->
    bind (wire_decode to_flt v item x) (fun vx ->
      bind (wire_decode_list to_flt v item rest) (fun vrest ->
        Ok (vx :: vrest)))

and wire_decode_fields (#num #flt: eqtype) (to_flt: num -> flt) (v: idl_vocab)
  (fs: list idl_field) (jfs: list (string & jval num flt))
  : Tot (outcome (list (string & option (idl_val num flt)))) (decreases %[((1 + fsize jfs) <: nat); (ftsize fs <: nat); (0 <: nat); (len fs <: nat)]) =
  match fs with
  | [] -> Ok []
  | MkField fname ftype freq :: rest ->
    (match find_field fname jfs with
     | Ok fv ->
       bind (wire_decode to_flt v ftype fv) (fun dv ->
         bind (wire_decode_fields to_flt v rest jfs) (fun drest ->
           Ok ((fname, Some dv) :: drest)))
     | Error msg ->
       if freq then Error msg
       else
         bind (wire_decode_fields to_flt v rest jfs) (fun drest ->
           Ok ((fname, None) :: drest)))

and wire_decode_node_fields (#num #flt: eqtype) (to_flt: num -> flt) (v: idl_vocab)
  (fs: list idl_field) (jfs: list (string & jval num flt))
  : Tot (outcome (list (string & option (idl_val num flt)))) (decreases %[((1 + fsize jfs) <: nat); (0 <: nat); (0 <: nat); (len fs <: nat)]) =
  match fs with
  | [] -> Ok []
  | MkField fname ftype freq :: rest ->
    (match find_field fname jfs with
     | Ok fv ->
       bind (wire_decode to_flt v ftype fv) (fun dv ->
         bind (wire_decode_node_fields to_flt v rest jfs) (fun drest ->
           Ok ((fname, Some dv) :: drest)))
     | Error msg ->
       if freq then Error msg
       else
         bind (wire_decode_node_fields to_flt v rest jfs) (fun drest ->
           Ok ((fname, None) :: drest)))

(* ======================================================================================
   3. Decoded value invariants: recursive `VNode` depth and symbol-table adherence
   ====================================================================================== *)

let max_nat (a b: nat) : Tot nat = if a >= b then a else b

let rec val_node_depth (#num #flt: eqtype) (v: idl_val num flt) : Tot nat (decreases v) =
  match v with
  | VList xs -> val_list_depth xs
  | VRecord fs -> val_fields_depth fs
  | VTagged _ fs -> val_fields_depth fs
  | VNode _ fs -> 1 + val_fields_depth fs
  | _ -> 0

and val_list_depth (#num #flt: eqtype) (xs: list (idl_val num flt)) : Tot nat (decreases xs) =
  match xs with
  | [] -> 0
  | x :: rest -> max_nat (val_node_depth x) (val_list_depth rest)

and val_fields_depth (#num #flt: eqtype) (fs: list (string & option (idl_val num flt))) : Tot nat (decreases fs) =
  match fs with
  | [] -> 0
  | (_, None) :: rest -> val_fields_depth rest
  | (_, Some fv) :: rest -> max_nat (val_node_depth fv) (val_fields_depth rest)

type symbol_table = list (string & list string)

let rec lookup_symbols (slot: string) (sym: symbol_table) : Tot (list string) =
  match sym with
  | [] -> []
  | (k, allowed) :: rest -> if k = slot then allowed else lookup_symbols slot rest

let rec val_symbols_ok (#num #flt: eqtype) (sym: symbol_table) (v: idl_vocab) (t: idl_type) (dv: idl_val num flt)
  : Tot bool (decreases dv) =
  match t, dv with
  | TSymbol slot, VStr s -> mem s (lookup_symbols slot sym)
  | TList item, VList xs -> val_list_symbols_ok sym v item xs
  | TRecord fs, VRecord dfs -> val_fields_symbols_ok sym v fs dfs
  | TTagged _ cs, VTagged tag dfs ->
    (match find_case tag cs with
     | None -> false
     | Some cfs -> val_fields_symbols_ok sym v cfs dfs)
  | TNodeRef, VNode tag dfs ->
    (match find_case tag v.vroot with
     | None -> false
     | Some cfs -> val_fields_symbols_ok sym v cfs dfs)
  | TStr, VStr _ -> true
  | TInt, VInt _ -> true
  | TBool, VBool _ -> true
  | TFloat, VFloat _ -> true
  | TEnum cases, VStr s -> mem s cases
  | _, _ -> false

and val_list_symbols_ok (#num #flt: eqtype) (sym: symbol_table) (v: idl_vocab) (item: idl_type) (xs: list (idl_val num flt))
  : Tot bool (decreases xs) =
  match xs with
  | [] -> true
  | x :: rest -> val_symbols_ok sym v item x && val_list_symbols_ok sym v item rest

and val_fields_symbols_ok (#num #flt: eqtype) (sym: symbol_table) (v: idl_vocab)
  (fs: list idl_field) (dfs: list (string & option (idl_val num flt)))
  : Tot bool (decreases dfs) =
  match fs, dfs with
  | [], [] -> true
  | MkField fn _ freq :: frest, (dn, None) :: drest ->
    fn = dn && not freq && val_fields_symbols_ok sym v frest drest
  | MkField fn ft _ :: frest, (dn, Some fv) :: drest ->
    fn = dn && val_symbols_ok sym v ft fv && val_fields_symbols_ok sym v frest drest
  | _, _ -> false

(* ======================================================================================
   4. Bounded-depth Constrained-Decoding Grammar IR, Compiler, and Ordered Recognizer
   ====================================================================================== *)

type gnode =
  | GEmpty    : gnode
  | GStr      : gnode
  | GInt      : gnode
  | GBool     : gnode
  | GFloat    : gnode
  | GStrSet   : allowed:list string -> gnode
  | GEmptyArr : gnode
  | GArr      : item:gnode -> gnode
  | GObj      : props:list gprop -> gnode
  | GAlt      : branches:list gnode -> gnode

and gprop =
  | MkProp : pname:string -> pval:gnode -> prequired:bool -> gprop

let rec gsize (g: gnode) : Tot pos =
  match g with
  | GArr item -> 1 + gsize item
  | GObj ps -> 1 + gpsize ps
  | GAlt bs -> 1 + gbsize bs
  | _ -> 1

and gpsize (ps: list gprop) : Tot nat =
  match ps with
  | [] -> 0
  | MkProp _ pv _ :: rest -> 1 + gsize pv + gpsize rest

and gbsize (bs: list gnode) : Tot nat =
  match bs with
  | [] -> 0
  | b :: rest -> 1 + gsize b + gbsize rest

let mk_gstr_set (allowed: list string) : Tot gnode =
  match allowed with
  | [] -> GEmpty
  | _ -> GStrSet allowed

let mk_garr (item: gnode) : Tot gnode =
  match item with
  | GEmpty -> GEmptyArr
  | _ -> GArr item

let rec simplify_props (ps: list gprop) : Tot (option (list gprop)) =
  match ps with
  | [] -> Some []
  | MkProp pn pv preq :: rest ->
    if GEmpty? pv then
      if preq then None
      else simplify_props rest
    else
      (match simplify_props rest with
       | None -> None
       | Some kept -> Some (MkProp pn pv preq :: kept))

let mk_gobj (ps: list gprop) : Tot gnode =
  match simplify_props ps with
  | None -> GEmpty
  | Some kept -> GObj kept

let rec filter_non_empty (bs: list gnode) : Tot (list gnode) =
  match bs with
  | [] -> []
  | GEmpty :: rest -> filter_non_empty rest
  | b :: rest -> b :: filter_non_empty rest

let mk_galt (bs: list gnode) : Tot gnode =
  match filter_non_empty bs with
  | [] -> GEmpty
  | [single] -> single
  | many -> GAlt many

let rec compile_type (d: nat) (sym: symbol_table) (v: idl_vocab) (t: idl_type)
  : Tot gnode (decreases %[(d <: nat); (tsize t <: nat); (2 <: nat); (0 <: nat)]) =
  match t with
  | TStr -> GStr
  | TInt -> GInt
  | TBool -> GBool
  | TFloat -> GFloat
  | TEnum cases -> mk_gstr_set cases
  | TSymbol slot -> mk_gstr_set (lookup_symbols slot sym)
  | TList item -> mk_garr (compile_type d sym v item)
  | TRecord fs -> mk_gobj (compile_fields d sym v fs)
  | TTagged disc cs -> mk_galt (compile_cases d sym v disc cs)
  | TNodeRef ->
    if d = 0 then GEmpty
    else mk_galt (compile_node_cases (d - 1) sym v v.vdisc v.vroot)

and compile_fields (d: nat) (sym: symbol_table) (v: idl_vocab) (fs: list idl_field)
  : Tot (list gprop) (decreases %[(d <: nat); (ftsize fs <: nat); (1 <: nat); (len fs <: nat)]) =
  match fs with
  | [] -> []
  | MkField fn ft freq :: rest ->
    MkProp fn (compile_type d sym v ft) freq :: compile_fields d sym v rest

and compile_cases (d: nat) (sym: symbol_table) (v: idl_vocab) (disc: string) (cs: list idl_case)
  : Tot (list gnode) (decreases %[(d <: nat); (ctsize cs <: nat); (1 <: nat); (len cs <: nat)]) =
  match cs with
  | [] -> []
  | MkCase ctag cfs :: rest ->
    let disc_prop = MkProp disc (GStrSet [ctag]) true in
    mk_gobj (disc_prop :: compile_fields d sym v cfs) :: compile_cases d sym v disc rest

and compile_node_cases (d_next: nat) (sym: symbol_table) (v: idl_vocab) (disc: string) (cs: list idl_case)
  : Tot (list gnode) (decreases %[((d_next + 1) <: nat); (0 <: nat); (0 <: nat); (len cs <: nat)]) =
  match cs with
  | [] -> []
  | MkCase ctag cfs :: rest ->
    let disc_prop = MkProp disc (GStrSet [ctag]) true in
    mk_gobj (disc_prop :: compile_fields d_next sym v cfs) :: compile_node_cases d_next sym v disc rest

let compile_grammar (max_d: nat{1 <= max_d /\ max_d <= max_node_depth})
  (sym: symbol_table) (v: idl_vocab) (t: idl_type) : Tot gnode =
  compile_type max_d sym v t

let rec grammar_accepts (#num #flt: eqtype) (g: gnode) (el: jval num flt)
  : Tot bool (decreases %[(gsize g <: nat); (jsize el <: nat); (1 <: nat)]) =
  match g with
  | GEmpty -> false
  | GStr -> JStr? el
  | GInt -> JInt? el
  | GBool -> JBool? el
  | GFloat -> JFloat? el || JInt? el
  | GStrSet allowed ->
    (match el with
     | JStr s -> mem s allowed
     | _ -> false)
  | GEmptyArr ->
    (match el with
     | JArr [] -> true
     | _ -> false)
  | GArr item ->
    (match el with
     | JArr xs -> grammar_accepts_list item xs
     | _ -> false)
  | GObj ps ->
    (match el with
     | JObj jfs -> grammar_accepts_props ps jfs
     | _ -> false)
  | GAlt bs -> grammar_accepts_alt bs el

and grammar_accepts_list (#num #flt: eqtype) (item: gnode) (xs: list (jval num flt))
  : Tot bool (decreases %[(gsize item <: nat); ((1 + jsizes xs) <: nat); (0 <: nat)]) =
  match xs with
  | [] -> true
  | x :: rest -> grammar_accepts item x && grammar_accepts_list item rest

and grammar_accepts_props (#num #flt: eqtype) (ps: list gprop) (jfs: list (string & jval num flt))
  : Tot bool (decreases %[((1 + gpsize ps) <: nat); ((1 + fsize jfs) <: nat); (0 <: nat)]) =
  match ps with
  | [] -> Nil? jfs
  | MkProp pn pv preq :: prest ->
    (match jfs with
     | [] -> not preq && grammar_accepts_props #num #flt prest []
     | (jk, jv) :: jrest ->
       if jk = pn then
         grammar_accepts pv jv && grammar_accepts_props prest jrest
       else
         not preq && grammar_accepts_props prest jfs)

and grammar_accepts_alt (#num #flt: eqtype) (bs: list gnode) (el: jval num flt)
  : Tot bool (decreases %[((1 + gbsize bs) <: nat); (jsize el <: nat); (0 <: nat)]) =
  match bs with
  | [] -> false
  | b :: rest -> grammar_accepts b el || grammar_accepts_alt rest el

(* ======================================================================================
   5. Bridge lemmas: smart constructors, lockstep property order -> `WireDecode.find_field`
   ====================================================================================== *)

let rec prop_names (ps: list gprop) : Tot (list string) =
  match ps with
  | [] -> []
  | MkProp pn _ _ :: rest -> pn :: prop_names rest

let rec compile_fields_names (d: nat) (sym: symbol_table) (v: idl_vocab) (fs: list idl_field)
  : Lemma (ensures prop_names (compile_fields d sym v fs) == field_names fs) (decreases fs) =
  match fs with
  | [] -> ()
  | _ :: rest -> compile_fields_names d sym v rest

let rec mem_simplify_props (name: string) (ps: list gprop) (kept: list gprop)
  : Lemma (requires simplify_props ps == Some kept /\ not (mem name (prop_names ps)))
          (ensures not (mem name (prop_names kept)))
          (decreases ps) =
  match ps with
  | [] -> ()
  | MkProp _ pv _ :: rest ->
    if GEmpty? pv then
      mem_simplify_props name rest kept
    else
      (match simplify_props rest with
       | Some krest -> mem_simplify_props name rest krest
       | None -> ())

let rec distinct_simplify_props (ps: list gprop) (kept: list gprop)
  : Lemma (requires simplify_props ps == Some kept /\ distinct (prop_names ps) == true)
          (ensures distinct (prop_names kept) == true)
          (decreases ps) =
  match ps with
  | [] -> ()
  | MkProp pn pv _ :: rest ->
    if GEmpty? pv then
      distinct_simplify_props rest kept
    else
      (match simplify_props rest with
       | Some krest ->
         mem_simplify_props pn rest krest;
         distinct_simplify_props rest krest
       | None -> ())

let rec absent_from_kept_is_missing (#num #flt: eqtype) (name: string)
  (kept: list gprop) (jfs: list (string & jval num flt))
  : Lemma (requires grammar_accepts_props kept jfs == true /\ not (mem name (prop_names kept)))
          (ensures find_field name jfs == Error ("missing property: " ^ name))
          (decreases kept) =
  match kept with
  | [] -> ()
  | MkProp pn _ _ :: prest ->
    (match jfs with
     | [] -> ()
     | (jk, _) :: jrest ->
       if jk = pn then
         absent_from_kept_is_missing name prest jrest
       else
         absent_from_kept_is_missing name prest jfs)

let head_prop_lookup (#num #flt: eqtype) (pn: string) (pv: gnode) (preq: bool)
  (prest: list gprop) (jfs: list (string & jval num flt))
  : Lemma (requires grammar_accepts_props (MkProp pn pv preq :: prest) jfs == true /\
                    not (mem pn (prop_names prest)))
          (ensures (match jfs with
                    | (jk, jv) :: jrest ->
                      if jk = pn then
                        find_field pn jfs == Ok jv /\
                        grammar_accepts pv jv == true /\
                        grammar_accepts_props prest jrest == true
                      else
                        not preq /\
                        grammar_accepts_props prest jfs == true /\
                        find_field pn jfs == Error ("missing property: " ^ pn)
                    | [] ->
                      not preq /\
                      grammar_accepts_props #num #flt prest [] == true /\
                      find_field pn jfs == Error ("missing property: " ^ pn))) =
  match jfs with
  | [] -> ()
  | (jk, _) :: _ ->
    if jk = pn then ()
    else absent_from_kept_is_missing pn prest jfs

let mk_galt_drop_false (#num #flt: eqtype) (head_g: gnode) (tail_bs: list gnode) (el: jval num flt)
  : Lemma (requires grammar_accepts head_g el == false /\
                    grammar_accepts (mk_galt (head_g :: tail_bs)) el == true)
          (ensures grammar_accepts (mk_galt tail_bs) el == true) =
  if GEmpty? head_g then ()
  else
    (match filter_non_empty tail_bs with
     | [] -> ()
     | [_] -> ()
     | _ :: _ :: _ -> ())

let rec find_case_mem (tag: string) (cs: list idl_case)
  : Lemma (ensures Some? (find_case tag cs) ==> mem tag (case_tags cs) == true)
          (decreases cs) =
  match cs with
  | [] -> ()
  | MkCase ctag _ :: rest -> if ctag = tag then () else find_case_mem tag rest

let rec compile_node_cases_eq_cases (d: nat) (sym: symbol_table) (v: idl_vocab) (disc: string) (cs: list idl_case)
  : Lemma (ensures compile_node_cases d sym v disc cs == compile_cases d sym v disc cs)
          (decreases cs) =
  match cs with
  | [] -> ()
  | _ :: rest -> compile_node_cases_eq_cases d sym v disc rest

let rec find_matching_case (#num #flt: eqtype)
  (d: nat) (sym: symbol_table) (v: idl_vocab) (disc: string)
  (cs: list idl_case) (el: jval num flt)
  : Pure (string & list idl_field)
    (requires distinct (case_tags cs) == true /\
              wf_cases disc cs == true /\
              grammar_accepts (mk_galt (compile_cases d sym v disc cs)) el == true)
    (ensures fun (ctag, cfs) ->
      find_case ctag cs == Some cfs /\
      not (mem disc (field_names cfs)) /\
      distinct (field_names cfs) == true /\
      wf_fields cfs == true /\
      grammar_accepts (mk_gobj (MkProp disc (GStrSet [ctag]) true :: compile_fields d sym v cfs)) el == true)
    (decreases cs) =
  let MkCase ctag cfs :: crest = cs in
  let case_g = mk_gobj (MkProp disc (GStrSet [ctag]) true :: compile_fields d sym v cfs) in
  if grammar_accepts case_g el then (ctag, cfs)
  else begin
    mk_galt_drop_false case_g (compile_cases d sym v disc crest) el;
    let (rtag, rcfs) = find_matching_case d sym v disc crest el in
    find_case_mem rtag crest;
    (rtag, rcfs)
  end

(* ======================================================================================
   6. Main Soundness Theorems (`symbol_binding_soundness` & `grammar_accepts_implies_wire_decode_ok`)
   ====================================================================================== *)

(* THEOREM 1 — Symbol-binding soundness:
   1. When `lookup_symbols slot sym == []`, `compile_type` produces `GEmpty` and accepts no `jval`.
   2. Every `el` accepted at `TSymbol slot` is `JStr s` with `ListAlgebra.mem s (lookup_symbols slot sym)`. *)
let symbol_binding_soundness (#num #flt: eqtype)
  (d: nat) (sym: symbol_table) (v: idl_vocab) (slot: string) (el: jval num flt)
  : Lemma (ensures
      (Nil? (lookup_symbols slot sym) ==>
         (compile_type d sym v (TSymbol slot) == GEmpty /\
          grammar_accepts (compile_type d sym v (TSymbol slot)) el == false)) /\
      (grammar_accepts (compile_type d sym v (TSymbol slot)) el == true ==>
         (JStr? el /\ mem (JStr?.s el) (lookup_symbols slot sym) == true))) =
  ()

(* Depth-cap boundary lemma: at depth 0, recursive `TNodeRef` compiles to `GEmpty` and rejects every `jval`. *)
let depth_zero_rejects_recursive_node (#num #flt: eqtype)
  (sym: symbol_table) (v: idl_vocab) (el: jval num flt)
  : Lemma (ensures compile_type 0 sym v TNodeRef == GEmpty /\
                   grammar_accepts (compile_type 0 sym v TNodeRef) el == false) =
  ()

let rec grammar_sound_type (#num #flt: eqtype) (to_flt: num -> flt)
  (d: nat) (sym: symbol_table) (v: idl_vocab) (t: idl_type) (el: jval num flt)
  : Lemma (requires wf_vocab v == true /\ wf_type t == true /\
                    grammar_accepts (compile_type d sym v t) el == true)
          (ensures (let r = wire_decode to_flt v t el in
                    Ok? r /\
                    val_node_depth (Ok?.v r) <= d /\
                    val_symbols_ok sym v t (Ok?.v r) == true))
          (decreases %[(d <: nat); (jsize el <: nat); (tsize t <: nat); (3 <: nat); (0 <: nat)]) =
  match t with
  | TStr -> ()
  | TInt -> ()
  | TBool -> ()
  | TFloat -> ()
  | TEnum _ -> ()
  | TSymbol _ -> ()
  | TList item ->
    let JArr xs = el in
    let g_item = compile_type d sym v item in
    if GEmpty? g_item then ()
    else grammar_sound_list to_flt d sym v item xs
  | TRecord fs ->
    let JObj all_jfs = el in
    let raw_ps = compile_fields d sym v fs in
    compile_fields_names d sym v fs;
    let Some kept = simplify_props raw_ps in
    distinct_simplify_props raw_ps kept;
    grammar_sound_fields to_flt d sym v fs raw_ps kept all_jfs all_jfs
  | TTagged disc cs ->
    let (ctag, cfs) = find_matching_case d sym v disc cs el in
    let JObj all_jfs = el in
    let raw_ps = compile_fields d sym v cfs in
    compile_fields_names d sym v cfs;
    let Some krest = simplify_props raw_ps in
    mem_simplify_props disc raw_ps krest;
    distinct_simplify_props raw_ps krest;
    head_prop_lookup disc (GStrSet [ctag]) true krest all_jfs;
    let (jk, jv) :: jrest = all_jfs in
    let JStr tag_s = jv in
    assert (jk == disc /\ tag_s == ctag);
    assert (find_field disc all_jfs == Ok (JStr ctag));
    grammar_sound_fields to_flt d sym v cfs raw_ps krest all_jfs jrest
  | TNodeRef ->
    let d_next : nat = d - 1 in
    compile_node_cases_eq_cases d_next sym v v.vdisc v.vroot;
    let (ctag, cfs) = find_matching_case d_next sym v v.vdisc v.vroot el in
    let JObj all_jfs = el in
    let raw_ps = compile_fields d_next sym v cfs in
    compile_fields_names d_next sym v cfs;
    let Some krest = simplify_props raw_ps in
    mem_simplify_props v.vdisc raw_ps krest;
    distinct_simplify_props raw_ps krest;
    head_prop_lookup v.vdisc (GStrSet [ctag]) true krest all_jfs;
    let (jk, jv) :: jrest = all_jfs in
    let JStr tag_s = jv in
    assert (jk == v.vdisc /\ tag_s == ctag);
    assert (find_field v.vdisc all_jfs == Ok (JStr ctag));
    grammar_sound_node_fields to_flt d_next sym v cfs raw_ps krest all_jfs jrest

and grammar_sound_list (#num #flt: eqtype) (to_flt: num -> flt)
  (d: nat) (sym: symbol_table) (v: idl_vocab) (item: idl_type) (xs: list (jval num flt))
  : Lemma (requires wf_vocab v == true /\ wf_type item == true /\
                    grammar_accepts_list (compile_type d sym v item) xs == true)
          (ensures (let r = wire_decode_list to_flt v item xs in
                    Ok? r /\
                    val_list_depth (Ok?.v r) <= d /\
                    val_list_symbols_ok sym v item (Ok?.v r) == true))
          (decreases %[(d <: nat); ((1 + jsizes xs) <: nat); (tsize item <: nat); (0 <: nat); (len xs <: nat)]) =
  match xs with
  | [] -> ()
  | x :: rest ->
    grammar_sound_type to_flt d sym v item x;
    grammar_sound_list to_flt d sym v item rest

and grammar_sound_fields (#num #flt: eqtype) (to_flt: num -> flt)
  (d: nat) (sym: symbol_table) (v: idl_vocab)
  (fs: list idl_field) (raw_ps kept: list gprop)
  (all_jfs cur_jfs: list (string & jval num flt))
  : Lemma (requires wf_vocab v == true /\ wf_fields fs == true /\
                    raw_ps == compile_fields d sym v fs /\
                    simplify_props raw_ps == Some kept /\
                    distinct (field_names fs) == true /\
                    distinct (prop_names kept) == true /\
                    fsize cur_jfs <= fsize all_jfs /\
                    grammar_accepts_props kept cur_jfs == true /\
                    (forall (nm: string). mem nm (field_names fs) ==>
                      find_field nm all_jfs == find_field nm cur_jfs))
          (ensures (let r = wire_decode_fields to_flt v fs all_jfs in
                    Ok? r /\
                    val_fields_depth (Ok?.v r) <= d /\
                    val_fields_symbols_ok sym v fs (Ok?.v r) == true))
          (decreases %[(d <: nat); ((1 + fsize all_jfs) <: nat); (ftsize fs <: nat); (1 <: nat); (len fs <: nat)]) =
  match fs with
  | [] -> ()
  | MkField fn ft freq :: frest ->
    let MkProp _ pv _ :: prest = raw_ps in
    compile_fields_names d sym v frest;
    if GEmpty? pv then begin
      mem_simplify_props fn prest kept;
      absent_from_kept_is_missing fn kept cur_jfs;
      grammar_sound_fields to_flt d sym v frest prest kept all_jfs cur_jfs
    end else begin
      let Some krest = simplify_props prest in
      head_prop_lookup fn pv freq krest cur_jfs;
      (match cur_jfs with
       | [] ->
         grammar_sound_fields to_flt d sym v frest prest krest all_jfs []
       | (jk, jv) :: jrest ->
         if jk = fn then begin
           grammar_sound_type to_flt d sym v ft jv;
           grammar_sound_fields to_flt d sym v frest prest krest all_jfs jrest
         end else begin
           grammar_sound_fields to_flt d sym v frest prest krest all_jfs cur_jfs
         end)
    end

and grammar_sound_node_fields (#num #flt: eqtype) (to_flt: num -> flt)
  (d_next: nat) (sym: symbol_table) (v: idl_vocab)
  (fs: list idl_field) (raw_ps kept: list gprop)
  (all_jfs cur_jfs: list (string & jval num flt))
  : Lemma (requires wf_vocab v == true /\ wf_fields fs == true /\
                    raw_ps == compile_fields d_next sym v fs /\
                    simplify_props raw_ps == Some kept /\
                    distinct (field_names fs) == true /\
                    distinct (prop_names kept) == true /\
                    fsize cur_jfs <= fsize all_jfs /\
                    grammar_accepts_props kept cur_jfs == true /\
                    (forall (nm: string). mem nm (field_names fs) ==>
                      find_field nm all_jfs == find_field nm cur_jfs))
          (ensures (let r = wire_decode_node_fields to_flt v fs all_jfs in
                    Ok? r /\
                    val_fields_depth (Ok?.v r) <= d_next /\
                    val_fields_symbols_ok sym v fs (Ok?.v r) == true))
          (decreases %[(d_next <: nat); ((1 + fsize all_jfs) <: nat); (ftsize fs <: nat); (2 <: nat); (len fs <: nat)]) =
  match fs with
  | [] -> ()
  | MkField fn ft freq :: frest ->
    let MkProp _ pv _ :: prest = raw_ps in
    compile_fields_names d_next sym v frest;
    if GEmpty? pv then begin
      mem_simplify_props fn prest kept;
      absent_from_kept_is_missing fn kept cur_jfs;
      grammar_sound_node_fields to_flt d_next sym v frest prest kept all_jfs cur_jfs
    end else begin
      let Some krest = simplify_props prest in
      head_prop_lookup fn pv freq krest cur_jfs;
      (match cur_jfs with
       | [] ->
         grammar_sound_node_fields to_flt d_next sym v frest prest krest all_jfs []
       | (jk, jv) :: jrest ->
         if jk = fn then begin
           grammar_sound_type to_flt d_next sym v ft jv;
           grammar_sound_node_fields to_flt d_next sym v frest prest krest all_jfs jrest
         end else begin
           grammar_sound_node_fields to_flt d_next sym v frest prest krest all_jfs cur_jfs
         end)
    end

(* THEOREM 2 — Top-level Constrained-Decoding Soundness (`grammar_accepts_implies_wire_decode_ok`):
   Every JSON value accepted by `compile_grammar max_d sym v t` (for `1 <= max_d <= Limits.max_node_depth`)
   decodes to `Ok dv` under `wire_decode` with zero wire errors, satisfies `val_node_depth dv <= max_d`
   (`<= 24`), and satisfies runtime symbol-table membership across all nested fields and branches. *)
let grammar_accepts_implies_wire_decode_ok (#num #flt: eqtype) (to_flt: num -> flt)
  (max_d: nat{1 <= max_d /\ max_d <= max_node_depth})
  (sym: symbol_table) (v: idl_vocab) (t: idl_type) (el: jval num flt)
  : Lemma (requires wf_vocab v == true /\ wf_type t == true /\
                    grammar_accepts (compile_grammar max_d sym v t) el == true)
          (ensures (let r = wire_decode to_flt v t el in
                    Ok? r /\
                    val_node_depth (Ok?.v r) <= max_d /\
                    val_node_depth (Ok?.v r) <= max_node_depth /\
                    val_symbols_ok sym v t (Ok?.v r) == true)) =
  grammar_sound_type to_flt max_d sym v t el

(* ======================================================================================
   7. Normalisation Twins (`twins` + `assert_norm`)
   ====================================================================================== *)

let sample_vocab : idl_vocab = {
  vdisc = "$type";
  vroot = [
    MkCase "lit" [
      MkField "col" (TSymbol "column") true;
      MkField "val" TInt true
    ];
    MkCase "neg" [
      MkField "inner" TNodeRef true;
      MkField "note" TStr false
    ]
  ]
}

let sample_syms : symbol_table = [ ("column", [ "revenue"; "units" ]) ]
let empty_syms  : symbol_table = [ ("column", []) ]

let j_lit_ok : jval int int =
  JObj [ ("$type", JStr "lit"); ("col", JStr "revenue"); ("val", JInt 42) ]

let j_lit_bad_sym : jval int int =
  JObj [ ("$type", JStr "lit"); ("col", JStr "secret"); ("val", JInt 42) ]

let j_lit_bad_order : jval int int =
  JObj [ ("col", JStr "revenue"); ("$type", JStr "lit"); ("val", JInt 42) ]

let j_depth2 : jval int int =
  JObj [ ("$type", JStr "neg"); ("inner", j_lit_ok) ]

let twins : list twin = [
  { tname = "depth1-accepts-leaf-and-decodes-ok";
    tholds = (fun () ->
      let g1 = compile_grammar 1 sample_syms sample_vocab TNodeRef in
      grammar_accepts g1 j_lit_ok &&
      Ok? (wire_decode (fun x -> x) sample_vocab TNodeRef j_lit_ok)) };
  { tname = "depth1-rejects-depth2-recursion";
    tholds = (fun () ->
      let g1 = compile_grammar 1 sample_syms sample_vocab TNodeRef in
      let g2 = compile_grammar 2 sample_syms sample_vocab TNodeRef in
      not (grammar_accepts g1 j_depth2) &&
      grammar_accepts g2 j_depth2 &&
      Ok? (wire_decode (fun x -> x) sample_vocab TNodeRef j_depth2)) };
  { tname = "symbol-table-rejects-out-of-table-and-empty-refuses";
    tholds = (fun () ->
      let g_pop = compile_grammar 2 sample_syms sample_vocab TNodeRef in
      let g_emp = compile_grammar 2 empty_syms sample_vocab TNodeRef in
      not (grammar_accepts g_pop j_lit_bad_sym) &&
      GEmpty? g_emp &&
      not (grammar_accepts g_emp j_lit_ok)) };
  { tname = "ordered-object-rejects-noncanonical-field-order";
    tholds = (fun () ->
      let g1 = compile_grammar 1 sample_syms sample_vocab TNodeRef in
      not (grammar_accepts g1 j_lit_bad_order)) }
]

let _ = assert_norm (twins_hold twins == true)
