(* SpecTec IL → Lean 4 (design.md 8.2)

   원칙: IL 구성 하나를 Lean 구성 하나로 옮긴다. 옮기지 못하는 정의는
   "-- 아직:" 주석으로 남기고, 그것에 기대는 정의도 함께 남긴다. *)

open Util.Source
open Il.Ast
module Mixop = Xl.Mixop
module Atom = Xl.Atom

exception Unsupported of string
let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

let env = ref Il.Env.empty
let partial_funs : (string, unit) Hashtbl.t = Hashtbl.create 64

(* ---------- 이름 ---------- *)

let keywords = [
  "at"; "by"; "do"; "else"; "end"; "fun"; "have"; "if"; "in"; "let"; "match";
  "then"; "with"; "where"; "from"; "show"; "Type"; "Prop"; "Sort"; "open";
  "import"; "structure"; "inductive"; "class"; "instance"; "theorem"; "def";
  "namespace"; "section"; "variable"; "universe"; "mutual"; "deriving";
  "extends"; "for"; "unless"; "return"; "try"; "catch"; "finally"; "mut";
  "macro"; "syntax"; "notation"; "abbrev"; "example"; "axiom"; "opaque";
  "local"; "private"; "protected"; "partial"; "noncomputable"; "set_option";
  "attribute"; "export"; "calc"; "suffices"; "obtain"; "using"; "this";
  "break"; "continue"; "fun"; "λ"; "forall"; "exists"; "Π"; "Σ"; "at";
]

let is_plain s =
  s <> ""
  && (match s.[0] with 'a'..'z' | 'A'..'Z' | '_' -> true | _ -> false)
  && String.for_all (function
       | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true | _ -> false) s
  && not (List.mem s keywords)
  && s <> "_"

let q s =
  if is_plain s then s
  else begin
    if String.contains s '\xc2' && false then ();
    "«" ^ s ^ "»"
  end

(* Lean이 inductive마다 만드는 이름과 겹치지 않게 *)
let auto_names = [ "rec"; "recOn"; "casesOn"; "below"; "brecOn"; "ibelow"; "binductionOn";
                   "noConfusion"; "noConfusionType"; "ctorIdx"; "ctorElim"; "ctorElimType"; "sizeOf_spec" ]
let member_name s = if List.mem s auto_names then s ^ "_" else s

let typ_name (id : id) = q id.it
let fun_name (id : id) = q ("$" ^ id.it)
let ctor_name mixop = q (member_name (Mixop.to_string mixop))
let field_name atom = q (Atom.to_string atom)
let inst_name (id : id) k = typ_name id ^ ".inst" ^ string_of_int k

(* 지역 변수 이름: 전역 이름과 겹치면 ' 를 붙인다. *)
let globals : (string, unit) Hashtbl.t = Hashtbl.create 1024

module SMap = Map.Make (String)
type scope = { vars : string SMap.t; used : string list; tys : Il.Ast.typ SMap.t; pv : string list }
(* pv: 지금 패턴이 묶은 IL 변수 (비선형 판정용) *)
let empty_scope = { vars = SMap.empty; used = []; tys = SMap.empty; pv = [] }
let with_ty sc x t = { sc with tys = SMap.add x t sc.tys }

let bind_var sc (x : string) =
  let rec fresh n = if Hashtbl.mem globals n || List.mem n sc.used then fresh (n ^ "'") else n in
  let base = if is_plain x then x else x in
  let n = fresh base in
  { sc with vars = SMap.add x n sc.vars; used = n :: sc.used; tys = SMap.remove x sc.tys }, q n

let tkey x = "T:" ^ x
let bind_tvar sc (x : string) =
  let sc', n = bind_var sc x in
  { sc' with vars = SMap.add (tkey x) (SMap.find x sc'.vars) (match SMap.find_opt x sc.vars with
        | Some old -> SMap.add x old sc'.vars | None -> SMap.remove x sc'.vars) }, n

(* 문법 기호 크기 `||G||`: 지금 생성 규칙에서 기호 G가 읽은 바이트 목록 변수 *)
let size_vars : (string * string) list ref = ref []

let var_ref sc (x : string) =
  if String.length x > 4 && String.sub x 0 2 = "||" then
    let g = String.sub x 2 (String.length x - 4) in
    (match List.assoc_opt g !size_vars with
     | Some w -> "(List.length " ^ w ^ ")"
     | None -> failwith ("grammar size: " ^ x))
  else
  match SMap.find_opt x sc.vars with
  | Some n -> q n
  | None -> q x

(* ---------- 공통 ---------- *)

let paren s = "(" ^ s ^ ")"
let app f args = match args with [] -> f | _ -> f ^ " " ^ String.concat " " (List.map paren args)

let find_typ id = Il.Env.find_opt_typ !env id

(* ---------- 손으로 쓴 내장 정의 (design.md 8.2, 8.4) ----------
   IL이 선언만 한 함수(hint(builtin))는 Builtin.lean.in의 항목으로 채운다.
     -- @def $f      전체 함수. 이어지는 줄은 보조 정의, `-- @body` 뒤는 몸
     -- @def? $f     Option 함수 (정의되지 않는 입력이 있음)
     -- @variable $f 구현이 정하는 값 (매개변수). Lean `variable`로 두어 모든 정리가 전칭한다
     -- @skip $f     쓰이지 않는 선언. 쓰는 정의가 있으면 그 정의가 실패한다
   몸은 매개변수를 IL 순서대로 받는 `fun`이다. 생성기가 시그니처를 쓰므로 타입은 IL이 정한다. *)
type builtin = BDef of bool * string * string | BVar | BSkip
let builtins : (string, builtin) Hashtbl.t = Hashtbl.create 128

let load_builtins (file : string) =
  let lines = In_channel.with_open_text file In_channel.input_all |> String.split_on_char '\n' in
  let flush cur = match cur with
    | None -> ()
    | Some (name, kind, helpers, body, in_body) ->
      let txt l = String.concat "\n" (List.rev l) in
      (* `-- @body`가 없으면 전부 몸이다 *)
      let helpers, body = if in_body then helpers, body else [], helpers in
      Hashtbl.replace builtins name (match kind with
          | `Def opt -> BDef (opt, txt helpers, txt body)
          | `Var -> BVar | `Skip -> BSkip) in
  let cur = ref None in
  List.iter (fun l ->
      let start kw = String.length l > String.length kw && String.sub l 0 (String.length kw) = kw in
      let arg kw = String.trim (String.sub l (String.length kw) (String.length l - String.length kw)) in
      let nm kw = let a = arg kw in if a <> "" && a.[0] = '$' then String.sub a 1 (String.length a - 1) else a in
      if start "-- @def? " then (flush !cur; cur := Some (nm "-- @def? ", `Def true, [], [], false))
      else if start "-- @def " then (flush !cur; cur := Some (nm "-- @def ", `Def false, [], [], false))
      else if start "-- @variable " then (flush !cur; cur := Some (nm "-- @variable ", `Var, [], [], false))
      else if start "-- @skip " then (flush !cur; cur := Some (nm "-- @skip ", `Skip, [], [], false))
      else if String.trim l = "-- @body" then
        (match !cur with Some (n, k, h, b, _) -> cur := Some (n, k, h, b, true) | None -> ())
      else match !cur with
        | Some (n, k, h, b, false) -> cur := Some (n, k, l :: h, b, false)
        | Some (n, k, h, b, true) -> cur := Some (n, k, h, l :: b, true)
        | None -> ()) lines;
  flush !cur;
  Hashtbl.iter (fun n b -> match b with BDef (true, _, _) -> Hashtbl.replace partial_funs n () | _ -> ()) builtins

(* 함수 절에서 쓰는 관계 조건 명제 (아래 prem_pis로 채운다) *)
let prem_props_fwd : (scope -> prem -> string list) ref = ref (fun _ _ -> assert false)

let is_family (id : id) =
  match find_typ id with
  | Some (ps, [ { it = InstD (_, args, _); _ } ]) ->
    (* 매개변수를 변수 그대로 받는 인스턴스 하나뿐이면 족이 아니다 *)
    not (List.length ps = List.length args
         && List.for_all2 (fun p a -> match p.it, a.it with
              | ExpP (x, _), ExpA { it = VarE y; _ } -> x.it = y.it
              | TypP x, TypA { it = VarT (y, []); _ } -> x.it = y.it
              | _ -> false) ps args)
  | Some (_, _) -> true
  | None -> false

let reduce t = match Il.Eval.reduce_typ !env t with Ok t | Error t -> t

(* 부분 타입 변환 함수: 필요한 것을 모았다가 정의 앞에 낸다 *)
let coerce_done : (string, unit) Hashtbl.t = Hashtbl.create 64
let coerce_pending : (id * id) list ref = ref []
let need_coerce id1 id2 =
  let k = id1.it ^ "<:" ^ id2.it in
  if not (Hashtbl.mem coerce_done k) && not (List.exists (fun (a, b) -> a.it ^ "<:" ^ b.it = k) !coerce_pending)
  then coerce_pending := (id1, id2) :: !coerce_pending

(* ---------- 부분 식 ---------- *)

type term = P of string | O of string
let counter = ref 0
let fresh () = incr counter; "v" ^ string_of_int !counter

(* 검사 붙은 값: 정의되려면 검사 g가 some이어야 하고, 값은 v 그대로다.
   값을 변수로 묶지 않으므로 그 값에 기대는 타입(예: lane_($lanetype(sh)))이 계산된다.
   문자열 자체도 올바른 Option 식이다. *)
let gtab : (string, string * string) Hashtbl.t = Hashtbl.create 1024
(* 함수 매개변수의 매개변수 목록 *)
let def_params : (string, param list) Hashtbl.t = Hashtbl.create 16
let mk_g g v = let s = paren g ^ " >>= fun _ => some " ^ paren v in Hashtbl.replace gtab s (g, v); O s

let map_t f = function
  | P s -> P (f s)
  | O s when Hashtbl.mem gtab s -> let g, v = Hashtbl.find gtab s in mk_g g (f v)
  | O s -> let v = fresh () in O (paren s ^ " >>= fun " ^ v ^ " => some " ^ paren (f v))
let map_tt (f : string -> term) = function
  | P s -> f s
  | O s when Hashtbl.mem gtab s ->
    let g, v = Hashtbl.find gtab s in
    (match f v with P r -> mk_g g r | O r -> O (paren g ^ " >>= fun _ => " ^ r))
  | O s -> let v = fresh () in
    (match f v with P r -> O (paren s ^ " >>= fun " ^ v ^ " => some " ^ paren r) | O r -> O (paren s ^ " >>= fun " ^ v ^ " => " ^ r))

let bindall (ts : term list) (k : string list -> term) : term =
  let binds = ref [] in
  let names = List.map (function
      | P s -> s
      | O s when Hashtbl.mem gtab s -> let g, v = Hashtbl.find gtab s in binds := ("_", g) :: !binds; v
      | O s -> let v = fresh () in binds := (v, s) :: !binds; v) ts in
  let bs = List.rev !binds in
  let wrap r = List.fold_right (fun (v, s) acc -> paren s ^ " >>= fun " ^ v ^ " => " ^ acc) bs r in
  let all_g = List.for_all (fun (v, _) -> v = "_") bs in
  let guards () = String.concat " >>= fun _ => " (List.map (fun (_, g) -> paren g) bs) in
  match bs, k names with
  | [], r -> r
  (* 검사만 묶었으면 값은 그대로 두고 검사를 합친다 *)
  | _, P r when all_g -> mk_g (guards ()) r
  | _, O r when all_g && Hashtbl.mem gtab r ->
    let g, v = Hashtbl.find gtab r in mk_g (guards () ^ " >>= fun _ => " ^ paren g) v
  | _, P r -> O (wrap ("some " ^ paren r))
  | _, O r -> O (wrap r)

(* ---------- 타입 ---------- *)

(* 서로 기대는 타입 묶음 안의 별칭: Lean의 mutual 안에는 abbrev를 못 두므로 펼친다 *)
let inline_alias : (string, param list * typ) Hashtbl.t = Hashtbl.create 8
let expand_alias (id : id) args =
  match Hashtbl.find_opt inline_alias id.it with
  | None -> None
  | Some (ps, body) ->
    let s = List.fold_left2 (fun s p a -> match p.it, a.it with
        | ExpP (x, _), ExpA e -> Il.Subst.add_varid s x e
        | TypP x, TypA t -> Il.Subst.add_typid s x t
        | _ -> s) Il.Subst.empty ps args in
    Some (Il.Subst.subst_typ s body)

let obligations : string list ref option ref = ref None
let with_obligations (f : unit -> 'a) : 'a * string list =
  let r = ref [] in
  obligations := Some r;
  Fun.protect ~finally:(fun () -> obligations := None) (fun () -> let x = f () in x, !r)

let rec typ sc (t : typ) : string =
  match t.it with
  | VarT (id, args) when Hashtbl.mem inline_alias id.it -> typ sc (Option.get (expand_alias id args))
  | VarT (id, args) ->
    (match find_typ id with
     | None -> var_ref sc (tkey id.it)  (* 타입 매개변수 *)
     | Some (ps, _) -> app (typ_name id) (args_at sc ps args))
  | BoolT -> "Bool"
  | NumT `NatT -> "Nat"
  | NumT `IntT -> "Int"
  | NumT `RatT -> "Rat"
  | NumT `RealT -> unsupported "real"
  | TextT -> "String"
  | TupT [] -> "Unit"
  | TupT [ (_, t1) ] -> typ sc t1
  | TupT xts ->
    let dep = List.exists (fun (x, _) ->
        List.exists (fun (_, t') -> Il.Free.(Set.mem x.it (free_typ t').varid)) xts) xts in
    if dep then unsupported "dependent tuple type"
    else String.concat " × " (List.map (fun (_, t) -> paren (typ sc t)) xts)
  | IterT (t1, Opt) -> "Option " ^ paren (typ sc t1)
  | IterT (t1, (List | List1 | ListN _)) -> "List " ^ paren (typ sc t1)

and arg sc (a : arg) : string =
  match a.it with
  | ExpA e -> exp sc e
  | TypA t -> typ sc t
  | DefA id when SMap.mem ("D:" ^ id.it) sc.vars -> SMap.find ("D:" ^ id.it) sc.vars
  | DefA id ->
    (* 함수 인자는 언제나 Option을 돌려주는 함수로 넘긴다 (부분 함수일 수 있으므로) *)
    if Hashtbl.mem partial_funs id.it then fun_name id
    else
      let n = match Il.Env.find_opt_def !env id with Some (ps, _, _) -> List.length ps | None -> 0 in
      let xs = List.init n (fun _ -> fresh ()) in
      "(fun " ^ String.concat " " xs ^ " => some " ^ paren (app (fun_name id) xs) ^ ")"
  | GramA _ -> unsupported "grammar argument"

(* ---------- 식 ----------
   IL 식은 정의되지 않을 수 있다 (doc/semantics/il). 식은 순수한 Lean 식(P) 또는
   Option 값을 내는 Lean 식(O)으로 옮긴다. O의 none이 "정의되지 않음"이다. *)

and num_lit (n : Xl.Num.num) =
  match n with
  | `Nat n -> "(" ^ Z.to_string n ^ " : Nat)"
  | `Int i -> "(" ^ Z.to_string i ^ " : Int)"
  | `Rat r -> "((" ^ Z.to_string (Q.num r) ^ " : Rat) / " ^ Z.to_string (Q.den r) ^ ")"
  | `Real _ -> unsupported "real literal"

and exp sc (e : exp) : string =
  match pexp sc e with
  | P s -> s
  | O _ -> unsupported "partial expression in total position: %s" (Il.Print.string_of_exp e)

and exp_at sc (e : exp) (t : typ) : string =
  match pexp_at sc e t with
  | P s -> s
  | O _ -> unsupported "partial expression in total position: %s" (Il.Print.string_of_exp e)

and typ_of sc (e : exp) : typ =
  match e.it with
  | VarE x -> (match SMap.find_opt x.it sc.tys with Some t' -> t' | None -> e.note)
  | _ -> e.note

and pexp_at sc (e : exp) (t : typ) : term =
  let te = typ_of sc e in
  map_t (fun s -> coerce_str s te t) (pexp sc e)

and coerce_str (e' : string) (t1 : typ) (t2 : typ) : string =
  let r1 = reduce t1 and r2 = reduce t2 in
  match r1.it, r2.it with
  | VarT (id1, _), VarT (id2, _) when id1.it = id2.it -> e'
  | (BoolT | NumT _ | TextT), _ when Il.Eval.equiv_typ !env t1 t2 -> e'
  | TupT _, TupT _ when Il.Eval.equiv_typ !env t1 t2 && Il.Eq.eq_typ r1 r2 -> e'
  | IterT (a, it1), IterT (b, it2) when (it1 = Opt) = (it2 = Opt) ->
    let inner = coerce_str "x" a b in
    if inner = "x" then e'
    else app (if it1 = Opt then "Option.map" else "List.map") [ "fun x => " ^ inner; e' ]
  (* 타입 족 사이의 변환: 인자가 같아지면 같은 타입이다. Lean이 정의상 같음을 확인하고,
     같지 않으면 생성 파일이 타입 검사에서 실패한다 *)
  | VarT (id1, _), _ when is_family id1 -> e'
  | _, VarT (id2, _) when is_family id2 -> e'
  | VarT (id1, []), VarT (id2, []) when not (is_family id1) && not (is_family id2) ->
    need_coerce id1 id2;
    app (typ_name id1 ^ ".to_" ^ id2.it) [ e' ]
  | _ -> unsupported "subtype coercion %s <: %s" (Il.Print.string_of_typ t1) (Il.Print.string_of_typ t2)

and pexp sc (e : exp) : term =
  match e.it with
  | VarE x -> P (var_ref sc x.it)
  | BoolE b -> P (string_of_bool b)
  | NumE n -> P (num_lit n)
  | TextE s -> P ("\"" ^ String.escaped s ^ "\"")
  | SubE (e1, t1, t2) -> map_t (fun s -> coerce_str s t1 t2) (pexp sc e1)
  | CallE (f, args) when SMap.mem ("D:" ^ f.it) sc.vars ->
    let ps = Option.value (Hashtbl.find_opt def_params f.it) ~default:[] in
    bindall (args_t sc ps args) (fun xs -> O (app (SMap.find ("D:" ^ f.it) sc.vars) xs))
  | CallE (f, args) ->
    let ps = match Il.Env.find_opt_def !env f with Some (ps, _, _) -> ps | None -> [] in
    let partial = Hashtbl.mem partial_funs f.it in
    bindall (args_t sc ps args) (fun xs ->
        let c = app (fun_name f) xs in if partial then O c else P c)
  | CaseE (mixop, e1, chk) ->
    let args = match e1.it with TupE es -> es | _ -> [ e1 ] in
    let tname, params = ctor_type sc e.note in
    let fts = match case_fields e.note mixop with
      | Some xts when List.length xts = List.length args ->
        let _, out = List.fold_left2 (fun (s, out) (x, t) a ->
            Il.Subst.add_varid s x a, out @ [ pexp_at sc a (Il.Subst.subst_typ s t) ])
            (Il.Subst.empty, []) xts args in out
      | _ -> List.map (pexp sc) args in
    let checked = chk = Checked || not (case_has_prems e.note mixop) in
    bindall fts (fun xs ->
        let c = app ("@" ^ tname ^ "." ^ ctor_name mixop) (params @ xs) in
        if checked then P c
        else mk_g (app ("@" ^ tname ^ "." ^ ctor_name mixop ^ ".ok?") (params @ xs)) c)
  | TupE [] -> P "()"
  | TupE es -> bindall (List.map (pexp sc) es) (fun xs -> P ("(" ^ String.concat ", " xs ^ ")"))
  | ProjE (e1, i) ->
    let n = match (reduce (typ_of sc e1)).it with TupT xts -> List.length xts | _ -> unsupported "proj" in
    map_t (fun s -> paren s ^ String.concat "" (List.init i (fun _ -> ".2")) ^ (if i = n - 1 then "" else ".1")) (pexp sc e1)
  | OptE None -> P "none"
  | OptE (Some e1) -> map_t (fun s -> app "some" [ s ]) (pexp sc e1)
  | TheE e1 ->
    (* !e: e가 some이어야 정의된다. 기본값이 있는 타입이면 값을 `getD`로 그대로 두어
       그 값에 기대는 타입(예: lit_(!($cunpack(zt))))이 호출하는 쪽과 문자 그대로 같아지게 한다 *)
    let dflt = match (reduce e.note).it with
      | NumT `NatT -> Some "0" | NumT `IntT -> Some "0"
      | _ -> nullary_ctor sc e.note in
    (match pexp sc e1, dflt with
     | P s, Some d -> mk_g s (paren s ^ ".getD " ^ paren d)
     | P s, None -> O s
     | O s, _ -> O (paren s ^ " >>= id"))
  | ListE es -> bindall (List.map (pexp sc) es) (fun xs -> P ("[" ^ String.concat ", " xs ^ "]"))
  | LenE e1 -> map_t (fun s -> app "List.length" [ s ]) (pexp sc e1)
  | LiftE e1 -> map_t (fun s -> app "Option.toList" [ s ]) (pexp sc e1)
  | MemE (e1, e2) -> bindall [ pexp sc e1; pexp sc e2 ] (fun xs -> P (app "decide" [ List.nth xs 0 ^ " ∈ " ^ List.nth xs 1 ]))
  | CatE (e1, e2) | CompE (e1, e2) ->
    bindall [ pexp_at sc e1 e.note; pexp_at sc e2 e.note ] (fun xs -> cat_t sc e.note (List.nth xs 0) (List.nth xs 1))
  | IdxE (e1, e2) -> bindall [ pexp sc e1; pexp sc e2 ] (fun xs -> O (paren (List.nth xs 0) ^ "[" ^ List.nth xs 1 ^ "]?"))
  | SliceE (e1, e2, e3) -> bindall [ pexp sc e1; pexp sc e2; pexp sc e3 ] (fun xs -> O (app "listSlice" xs))
  | DotE (e1, a) -> map_t (fun s -> paren s ^ "." ^ field_name a) (pexp sc e1)
  | UnE (op, nt, e1) ->
    map_t (fun s -> match op, nt with
        | `NotOp, _ -> "(!" ^ paren s ^ ")"
        | `PlusOp, _ -> s
        | `MinusOp, (`IntT | `RatT) -> "(-" ^ paren s ^ ")"
        | _ -> unsupported "unop") (pexp sc e1)
  | BinE (op, nt, e1, e2) ->
    bindall [ pexp sc e1; pexp sc e2 ] (fun xs ->
        let a = List.nth xs 0 and b = List.nth xs 1 in
        let inf o = P (paren (a ^ " " ^ o ^ " " ^ b)) in
        match op, nt with
        | `AndOp, _ -> inf "&&"
        | `OrOp, _ -> inf "||"
        | `ImplOp, _ -> P (paren ("!" ^ paren a ^ " || " ^ b))
        | `EquivOp, _ -> P (app "decide" [ a ^ " = " ^ b ])
        | `AddOp, _ -> inf "+"
        | `MulOp, _ -> inf "*"
        | `SubOp, `NatT -> O (app "natSub" xs)
        | `SubOp, _ -> inf "-"
        | `DivOp, `NatT -> O (app "natDiv" xs)
        | `DivOp, `IntT -> O (app "intDiv" xs)
        | `DivOp, `RatT -> O (app "ratDiv" xs)
        | `ModOp, `NatT -> O (app "natMod" xs)
        | `ModOp, `IntT -> O (app "intMod" xs)
        | `PowOp, (`NatT | `RatT) when (reduce e2.note).it = NumT `NatT -> inf "^"
        | `PowOp, `IntT when (reduce e2.note).it = NumT `NatT -> inf "^"
        | `PowOp, `IntT -> O (app "intPow" xs)
        | _ -> unsupported "binop %s" (Il.Print.string_of_exp e))
  | CmpE (op, _, e1, e2) ->
    let t1 = typ_of sc e1 in
    bindall [ pexp sc e1; pexp_at sc e2 t1 ] (fun xs ->
        let a = List.nth xs 0 and b = List.nth xs 1 in
        let d o = P (app "decide" [ a ^ " " ^ o ^ " " ^ b ]) in
        match op with
        | `EqOp -> d "=" | `NeOp -> d "≠"
        | `LtOp -> d "<" | `GtOp -> d ">" | `LeOp -> d "≤" | `GeOp -> d "≥")
  | CvtE (e1, t1, t2) ->
    map_tt (fun s -> match t1, t2 with
        | a, b when a = b -> P s
        | `NatT, `IntT -> P ("((" ^ s ^ " : Nat) : Int)")
        | `NatT, `RatT -> P ("((" ^ s ^ " : Nat) : Rat)")
        | `IntT, `RatT -> P ("((" ^ s ^ " : Int) : Rat)")
        | `IntT, `NatT -> O (app "intToNat" [ s ])
        | `RatT, `IntT -> O (app "ratToInt" [ s ])
        | `RatT, `NatT -> O (app "ratToNat" [ s ])
        | _ -> unsupported "cvt") (pexp sc e1)
  | IterE (body, (it, binds)) -> iter_exp sc e body it binds
  | StrE (efs, _) ->
    let fields = match Il.Eval.reduce_typdef !env e.note with
      | Ok { it = StructT tfs; _ } -> tfs | _ -> unsupported "struct type" in
    bindall (List.map (fun (a, e1) ->
        let ft = match List.find_opt (fun (a', _, _) -> Atom.eq a a') fields with
          | Some (_, (t, _, _), _) -> t | None -> e1.note in
        pexp_at sc e1 ft) efs) (fun xs ->
        P ("({ " ^ String.concat ", " (List.map2 (fun (a, _) x -> field_name a ^ " := " ^ x) efs xs) ^
           " } : " ^ typ sc e.note ^ ")"))
  | UncaseE (e1, mixop) ->
    let tname, _ = ctor_type sc (typ_of sc e1) in
    let n = match case_fields (typ_of sc e1) mixop with Some xts -> List.length xts | None -> unsupported "uncase" in
    let xs = List.init n (fun i -> "x" ^ string_of_int i) in
    let tup = match xs with [ x ] -> x | _ -> "(" ^ String.concat ", " xs ^ ")" in
    let single = match siblings_of (typ_of sc e1) with Some [ _ ] -> true | _ -> false in
    map_tt (fun s ->
        let arm = "| " ^ tname ^ "." ^ ctor_name mixop ^ String.concat "" (List.map (( ^ ) " ") xs) in
        if single then P ("(match " ^ s ^ " with " ^ arm ^ " => " ^ tup ^ ")")
        else O ("(match " ^ s ^ " with " ^ arm ^ " => some " ^ paren tup ^ " | _ => none)")) (pexp sc e1)
  | UpdE (e1, p, e2) ->
    bindall [ pexp sc e1 ] (fun bs -> upd_path sc p (List.hd bs) (fun _ -> pexp_at sc e2 p.note))
  | ExtE (e1, p, e2) ->
    bindall [ pexp sc e1 ] (fun bs -> upd_path sc p (List.hd bs) (fun v ->
        match (reduce p.note).it with
        | IterT (_, Opt) -> unsupported "extend option"
        | _ -> map_t (fun r -> paren (app "List.append" [ v; r ])) (pexp_at sc e2 p.note)))

(* 경로 갱신 (doc/semantics/il, Step_exp/UPD 규칙들): 경로 끝의 값 v를 leaf v로 바꾼다 *)
and upd_path sc (p : path) (base : string) (leaf : string -> term) : term =
  let opt = function P r -> "some " ^ paren r | O r -> r in
  match p.it with
  | RootP -> leaf base
  | DotP (p', a) ->
    upd_path sc p' base (fun v ->
        map_t (fun r -> "{ " ^ paren v ^ " with " ^ field_name a ^ " := " ^ r ^ " }")
          (leaf (paren v ^ "." ^ field_name a)))
  | IdxP (p', i) ->
    bindall [ pexp sc i ] (fun is ->
        upd_path sc p' base (fun v ->
            let y = fresh () in
            O (app "listModify" [ v; List.hd is; "fun " ^ y ^ " => " ^ opt (leaf y) ])))
  | SliceP (p', i, n) ->
    bindall [ pexp sc i; pexp sc n ] (fun xs ->
        upd_path sc p' base (fun v ->
            let y = fresh () in
            O (app "listSpliceM" ([ v ] @ xs @ [ "fun " ^ y ^ " => " ^ opt (leaf y) ]))))

(* 이어 붙이기: 리스트는 ++, 선택값은 둘 다 있으면 정의되지 않음, 레코드는 필드마다 *)
and cat_t sc (t : typ) (a : string) (b : string) : term =
  match (reduce t).it with
  | IterT (_, Opt) -> O (app "optCat" [ a; b ])
  | IterT _ -> P (paren (app "List.append" [ a; b ]))  (* ++ 의 인스턴스 찾기는 타입 족을 펼치지 않는다 *)
  | _ ->
    (match Il.Eval.reduce_typdef !env t with
     | Ok { it = StructT fs; _ } ->
       bindall (List.map (fun (f, (ft, _, _), _) ->
           cat_t sc ft (paren a ^ "." ^ field_name f) (paren b ^ "." ^ field_name f)) fs) (fun xs ->
           P ("({ " ^ String.concat ", " (List.map2 (fun (f, _, _) x -> field_name f ^ " := " ^ x) fs xs) ^
              " } : " ^ typ sc t ^ ")"))
     | _ -> unsupported "cat of %s" (Il.Print.string_of_typ t))

and iter_exp sc (e : exp) body it binds : term =
  (* 묶인 변수마다 원소 타입을 기록한다 *)
  let elem t = match (reduce t).it with IterT (t1, _) -> t1 | _ -> unsupported "iter elem" in
  match it, binds with
  | (List | List1 | ListN (_, None)), [ (x, xs) ] ->
    let sc', n = bind_var sc x.it in
    let sc' = with_ty sc' x.it (elem (typ_of sc xs)) in
    let src = pexp sc xs in
    let check = match it with
      | List1 -> fun s -> mk_g ("(if " ^ s ^ " ≠ [] then some () else none)") s
      | ListN (ne, None) -> fun s -> (match pexp sc ne with
          | P m -> mk_g ("(if List.length " ^ paren s ^ " = " ^ m ^ " then some () else none)") s
          | O _ -> unsupported "partial length")
      | _ -> fun s -> P s in
    let body_t = pexp sc' body in
    (match body.it with
     | VarE y when y.it = x.it -> map_tt check src
     | _ ->
       bindall [ src ] (fun ss ->
           let s = List.hd ss in
           let mapped = match body_t with
             | P b -> P (app "List.map" [ "fun " ^ n ^ " => " ^ b; s ])
             | O b -> O (app "List.mapM" [ "fun " ^ n ^ " => " ^ b; s ]) in
           match check "l", mapped with
           | P _, m -> m
           | _, m -> map_tt (fun l -> check l) m))
  | Opt, [ (x, xo) ] ->
    let sc', n = bind_var sc x.it in
    let sc' = with_ty sc' x.it (elem (typ_of sc xo)) in
    let body_t = pexp sc' body in
    (match body.it with
     | VarE y when y.it = x.it -> pexp sc xo
     | _ ->
       bindall [ pexp sc xo ] (fun ss ->
           let s = List.hd ss in
           match body_t with
           | P b -> P (app "Option.map" [ "fun " ^ n ^ " => " ^ b; s ])
           | O b -> O (app "optMapM" [ "fun " ^ n ^ " => " ^ b; s ])))
  | (List | List1 | ListN (_, None)), (_ :: _ :: _ as bs) when List.length bs <= 3 ->
    let sc', ns = List.fold_left (fun (sc', ns) (x, xs) ->
        let sc'', n = bind_var sc' x.it in
        with_ty sc'' x.it (elem (typ_of sc xs)), ns @ [ n ]) (sc, []) bs in
    let body_t = pexp sc' body in
    bindall (List.map (fun (_, xs) -> pexp sc xs) bs) (fun ss ->
        let k = List.length bs in
        let f = "fun " ^ String.concat " " ns ^ " => " ^
                (match body_t with P b -> "some " ^ paren b | O b -> b) in
        O (app ("zipMapM" ^ string_of_int k) (f :: ss)))
  | ListN (ne, None), [] ->
    bindall [ pexp sc ne; pexp sc body ] (fun xs -> P (app "List.replicate" xs))
  | ListN (ne, Some i), [] ->
    let sc', n = bind_var sc i.it in
    let sc' = with_ty sc' i.it (NumT `NatT $ e.at) in
    let body_t = pexp sc' body in
    bindall [ pexp sc ne ] (fun ss ->
        let r = app "List.range" ss in
        match body_t with
        | P b -> P (app "List.map" [ "fun " ^ n ^ " => " ^ b; r ])
        | O b -> O (app "List.mapM" [ "fun " ^ n ^ " => " ^ b; r ]))
  | _ -> unsupported "iteration %s" (Il.Print.string_of_exp e)

and args_t sc (ps : param list) (args : arg list) : term list =
  if List.length ps <> List.length args then List.map (fun a -> P (arg sc a)) args else
  let _, out = List.fold_left2 (fun (s, out) p a ->
      match p.it, a.it with
      | ExpP (x, t), ExpA e ->
        Il.Subst.add_varid s x e, out @ [ pexp_at sc e (Il.Subst.subst_typ s t) ]
      | TypP x, TypA t -> Il.Subst.add_typid s x t, out @ [ P (typ sc t) ]
      | _ -> s, out @ [ P (arg sc a) ]) (Il.Subst.empty, []) ps args in
  out

and case_has_prems (t : typ) mixop : bool =
  match Il.Eval.reduce_typdef !env t with
  | Ok { it = VariantT cs; _ } ->
    (match List.find_opt (fun (m, _, _) -> Mixop.eq m mixop) cs with
     | Some (_, (_, _, prems), _) -> prems <> []
     | None -> false)
  | _ -> false

and siblings_of (t : typ) : (string * int) list option =
  match Il.Eval.reduce_typdef !env t with
  | Ok { it = VariantT cs; _ } ->
    Some (List.map (fun (m, (tc, _, _), _) ->
        Mixop.to_string m, (match tc.it with TupT xts -> List.length xts | _ -> 1)) cs)
  | _ -> None

and case_fields (t : typ) mixop : (id * typ) list option =
  match Il.Eval.reduce_typdef !env t with
  | Ok { it = VariantT cs; _ } ->
    (match List.find_opt (fun (m, _, _) -> Mixop.eq m mixop) cs with
     | Some (_, (tc, _, _), _) -> (match tc.it with TupT xts -> Some xts | _ -> Some [ ("_" $ tc.at, tc) ])
     | None -> None)
  | _ -> None

(* 매개변수 타입에 맞춰 인자를 옮긴다 (암묵적 부분 타입) *)
and args_at sc (ps : param list) (args : arg list) : string list =
  let numeric i = match List.nth_opt ps i with
    | Some { it = ExpP (_, t); _ } -> (match (reduce t).it with NumT _ -> true | _ -> false)
    | _ -> false in
  List.mapi (fun i -> function
      | P s -> s
      | O s when Hashtbl.mem gtab s ->
        (* 검사 붙은 값: 타입에는 값을 그대로 쓰고, 규칙 안이면 검사를 가정으로 붙인다 *)
        let g, v = Hashtbl.find gtab s in
        (match !obligations with Some obl -> obl := !obl @ [ paren g ^ ".isSome = true" ] | None -> ());
        v
      | O s ->
        (* 타입 인자의 부분 식: 규칙/생성 규칙 안에서만, 정의됨을 가정으로 붙이고 그 값을 쓴다 *)
        (match !obligations with
         | Some obl when numeric i -> obl := !obl @ [ paren s ^ ".isSome = true" ]; paren s ^ ".getD 0"
         | _ ->
           (* 함수 시그니처의 타입: 정의되면 그 값, 아니면 아무 값. 정의되지 않는 타입에는 IL 값이 없다 *)
           (match List.nth_opt ps i with
            | Some { it = ExpP (_, t); _ } ->
              (match nullary_ctor sc t with
               | Some d -> paren s ^ ".getD " ^ paren d
               | None -> unsupported "partial type argument")
            | _ -> unsupported "partial type argument"))) (args_t sc ps args)

(* 인자 없는 생성자 하나 (기본값) *)
and nullary_ctor sc (t : typ) : string option =
  match Il.Eval.reduce_typdef !env t with
  | Ok { it = VariantT cs; _ } ->
    List.find_map (fun (m, (tc, _, _), _) -> match tc.it with
        | TupT [] -> let tname, params = ctor_type sc t in Some (app ("@" ^ tname ^ "." ^ ctor_name m) params)
        | _ -> None) cs
  | _ -> None

(* 족 타입에 맞는 인스턴스: (번호, 인스턴스 타입 정의, 치환) *)
and family_inst (id : id) (args : arg list) : int * quant list * deftyp * Il.Subst.subst =
  match find_typ id with
  | Some (_, insts) ->
    let rec go k = function
      | [] -> unsupported "no instance of %s" id.it
      | { it = InstD (qs, iargs, dt); _ } :: rest ->
        (match Il.Eval.match_list Il.Eval.match_arg !env Il.Subst.empty args iargs with
         | Ok (Some s) -> k, qs, dt, s
         | Ok None -> go (k + 1) rest
         | Error _ -> unsupported "undecided instance of %s" id.it)
    in go 0 insts
  | None -> unsupported "type %s" id.it

and inst_args sc qs s =
  List.map (fun qp -> match qp.it with
      | ExpP (x, _) -> exp sc (Il.Subst.find_varid s x)
      | TypP x -> typ sc (Il.Subst.find_typid s x)
      | _ -> unsupported "inst param") (inst_params qs)

(* 생성자가 속한 Lean 타입: 족이면 맞는 인스턴스의 보조 타입 *)
and ctor_type sc (t : typ) : string * string list =
  match (reduce t).it with
  | VarT (id, args) ->
    if not (is_family id) then typ_name id, (match find_typ id with
        | Some (ps, _) -> args_at sc ps args
        | None -> List.map (arg sc) args)
    else begin
      let k, qs, _, s = family_inst id args in
      inst_name id k, inst_args sc qs s
    end
  | _ -> unsupported "ctor type %s" (Il.Print.string_of_typ t)

and inst_params qs = List.filter (fun p -> match p.it with ExpP _ | TypP _ -> true | _ -> false) qs

(* ---------- 적격성 (wf) ----------
   IL 타입의 값은 경우 조건과 반복 길이를 지키는 것뿐이다. Lean 타입은 모양만
   옮기므로, 나머지는 술어 T.wf로 적는다. 추측한 값(MATCH-guess)은 이것을 지켜야 한다. *)

let wf_ids : (string, unit) Hashtbl.t = Hashtbl.create 64

let rec typ_needs_wf (t : typ) = match t.it with
  | VarT (id, args) when Hashtbl.mem inline_alias id.it -> typ_needs_wf (Option.get (expand_alias id args))
  | VarT (id, _) -> Hashtbl.mem wf_ids id.it
  | IterT (_, (List1 | ListN _)) -> true
  | IterT (t1, _) -> typ_needs_wf t1
  | TupT xts -> List.exists (fun (_, t) -> typ_needs_wf t) xts
  | _ -> false

let deftyp_needs_wf (dt : deftyp) = match dt.it with
  | AliasT t -> typ_needs_wf t
  | StructT fs -> List.exists (fun (_, (t, _, prems), _) -> prems <> [] || typ_needs_wf t) fs
  | VariantT cs -> List.exists (fun (_, (t, _, prems), _) -> prems <> [] || typ_needs_wf t) cs

let compute_wf (il : script) =
  let rec tys d = match d.it with
    | TypD (id, _, insts) -> [ id, insts ]
    | RecD ds -> List.concat_map tys ds
    | _ -> [] in
  let all = List.concat_map tys il in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter (fun (id, insts) ->
        if not (Hashtbl.mem wf_ids id.it)
        && List.exists (fun i -> let InstD (_, _, dt) = i.it in deftyp_needs_wf dt) insts
        then (Hashtbl.replace wf_ids id.it (); changed := true)) all
  done

(* 값 x가 타입 t에서 적격하다는 명제. 아무 조건이 없으면 None. *)
let rec wf_of sc (t : typ) (x : string) : string option =
  if not (typ_needs_wf t) then None else
  match t.it with
  | VarT (id, args) when Hashtbl.mem inline_alias id.it -> wf_of sc (Option.get (expand_alias id args)) x
  | VarT (id, args) ->
    (match find_typ id with
     | Some (ps, _) -> Some (app (typ_name id ^ ".wf") (args_at sc ps args @ [ x ]))
     | None -> None)
  | IterT (t1, it) ->
    let y = fresh () in
    let inner = wf_of sc t1 y in
    let each = match it, inner with
      | Opt, Some p -> Some ("(∀ " ^ y ^ ", " ^ x ^ " = some " ^ y ^ " → " ^ p ^ ")")
      | _, Some p -> Some ("(∀ " ^ y ^ " ∈ " ^ x ^ ", " ^ p ^ ")")
      | _, None -> None in
    let len = match it with
      | List1 -> Some (x ^ " ≠ []")
      | ListN (e, None) ->
        (match pexp_at sc e (NumT `NatT $ e.at) with
         | P n -> Some (x ^ ".length = " ^ paren n)
         | O _ -> unsupported "partial list length type")
      | ListN (_, Some _) -> unsupported "indexed list type"
      | _ -> None in
    (match List.filter_map Fun.id [ len; each ] with
     | [] -> None
     | ps -> Some (paren (String.concat " ∧ " ps)))
  | TupT [ (_, t1) ] -> wf_of sc t1 x
  | TupT xts ->
    let n = List.length xts in
    let comp i = if i = n - 1 then x ^ String.concat "" (List.init i (fun _ -> ".2"))
      else paren (x ^ String.concat "" (List.init i (fun _ -> ".2"))) ^ ".1" in
    (match List.filter_map Fun.id (List.mapi (fun i (_, t) -> wf_of sc t (comp i)) xts) with
     | [] -> None
     | ps -> Some (paren (String.concat " ∧ " ps)))
  | _ -> None


(* ---------- 패턴 ----------
   패턴 하나가 Lean 패턴 여러 개로 펼쳐질 수 있다 (부분 타입 변수).
   결과: (패턴 문자열, 범위, let 묶음) 목록 *)

let variant_cases (id : id) =
  match find_typ id with
  | Some ([], [ { it = InstD (_, _, { it = VariantT cs; _ }); _ } ]) -> cs
  | _ -> unsupported "not a plain variant: %s" id.it

(* 패턴 나무: 절이 모든 경우를 덮는지 생성기가 판단한다 *)
type ptree = PAny | PCon of string * (string * int) list option * ptree list
(* PCon (생성자, 같은 타입의 생성자 전부(무한하면 None), 인자) *)

let rec pat sc (e : exp) : (string * scope * (string * string) list * ptree) list =
  match e.it with
  | VarE x ->
    if List.mem x.it sc.pv then begin
      (* 비선형 패턴: 새 이름으로 받고 같음을 조건으로 건다 *)
      let prev = var_ref sc x.it in
      let sc', n = bind_var sc (x.it ^ "'") in
      let sc' = { sc' with vars = sc.vars } in
      [ n, sc', [ "=", prev ^ " = " ^ n ], PAny ]
    end else
      let sc', n = bind_var sc x.it in [ n, { (with_ty sc' x.it e.note) with pv = x.it :: sc.pv }, [], PAny ]
  | NumE (`Nat n) -> [ Z.to_string n, sc, [], PCon ("n" ^ Z.to_string n, None, []) ]
  | BoolE b -> [ string_of_bool b, sc, [], PCon (string_of_bool b, Some [ "true", 0; "false", 0 ], []) ]
  | TextE s -> [ "\"" ^ String.escaped s ^ "\"", sc, [], PCon ("s" ^ s, None, []) ]
  | SubE ({ it = VarE x; _ }, t1, t2) ->
    (match (reduce t1).it, (reduce t2).it with
     | VarT (id1, []), VarT (id2, []) ->
       need_coerce id1 id2;
       if List.mem x.it sc.pv then unsupported "nonlinear sub pattern";
       let sc', n = bind_var sc x.it in
       let sc' = { (with_ty sc' x.it t1) with pv = x.it :: sc.pv } in
       let sib = siblings_of t2 in
       List.map (fun (m, (tc, _, _), _) ->
           let k = match tc.it with TupT xts -> List.length xts | _ -> 1 in
           let ys = List.init k (fun _ -> fresh ()) in
           app (typ_name id2 ^ "." ^ ctor_name m) ys, sc',
           [ n, app (typ_name id1 ^ "." ^ ctor_name m) ys ], PCon (Mixop.to_string m, sib, List.map (fun _ -> PAny) ys))
         (variant_cases id1)
     | _ -> unsupported "sub pattern")
  | SubE ({ it = CaseE _; _ } as c, _, t2) ->
    (* 부분 타입의 생성자 값: 상위 타입의 같은 이름 생성자로 맞춘다 *)
    pat sc { c with note = t2 }
  | CatE (e1, { it = ListE es; _ }) when (match iter_ident e1 with
      | Some ({ it = VarE _; _ }, [ List ]) -> true | _ -> false) ->
    (* xs ++ [e1, …, ek]: 전체를 받고, 앞부분과 끝 k개를 나눈다 *)
    let x = match iter_ident e1 with Some ({ it = VarE x; _ }, _) -> x | _ -> assert false in
    if List.mem x.it sc.pv then unsupported "nonlinear snoc pattern";
    let l = fresh () in
    let k = string_of_int (List.length es) in
    let sc1, nx = bind_var sc x.it in
    let sc1 = { (with_ty sc1 x.it e1.note) with pv = x.it :: sc.pv } in
    List.map (fun (ps, sc2, ls2, _) ->
        l, sc2,
        [ nx, "List.take (List.length " ^ l ^ " - " ^ k ^ ") " ^ l;
          "@[" ^ String.concat ", " ps ^ "]", "List.drop (List.length " ^ l ^ " - " ^ k ^ ") " ^ l ] @ ls2,
        PAny) (pats sc1 es)
  | CaseE (mixop, e1, _) ->
    let args = match e1.it with TupE es -> es | _ -> [ e1 ] in
    let tname, _ = ctor_type sc e.note in
    let head = tname ^ "." ^ ctor_name mixop in
    let sib = siblings_of e.note in
    List.map (fun (ps, sc, ls, ts) -> app head ps, sc, ls, PCon (Mixop.to_string mixop, sib, ts)) (pats sc args)
  | TupE es ->
    List.map (fun (ps, sc, ls, ts) -> "(" ^ String.concat ", " ps ^ ")", sc, ls,
                                      PCon ("tup", Some [ "tup", List.length es ], ts)) (pats sc es)
  | ListE es ->
    List.map (fun (ps, sc, ls, ts) -> "[" ^ String.concat ", " ps ^ "]", sc, ls,
                                      List.fold_right (fun t acc -> PCon ("cons", lsig, [ t; acc ])) ts
                                        (PCon ("nil", lsig, []))) (pats sc es)
  | OptE None -> [ "none", sc, [], PCon ("none", osig, []) ]
  | OptE (Some e1) -> List.map (fun (p, sc, ls, t) -> app "some" [ p ], sc, ls, PCon ("some", osig, [ t ])) (pat sc e1)
  | IterE (_, _) when iter_ident e <> None ->
    let xs, its = Option.get (iter_ident e) in
    List.map (fun (p, sc', ls, t) ->
        let v = var_ref sc' (match xs.it with VarE x -> x.it | _ -> assert false) in
        p, sc', ls @ shape_guards sc' v its, t) (pat sc xs)
  | CatE ({ it = ListE es; _ }, rest) ->
    List.map (fun (ps, sc, ls, ts) ->
        String.concat " :: " (List.map paren ps), sc, ls,
        (let rec mk = function [ r ] -> r | t :: tl -> PCon ("cons", lsig, [ t; mk tl ]) | [] -> PAny in mk ts))
      (pats sc (es @ [ rest ]))
  | _ -> unsupported "pattern %s" (Il.Print.string_of_exp e)

(* 같은 값을 반복으로 다시 묶은 패턴 (x*{x <- xs}, 겹쳐도 됨): 변수 하나와 반복 모양 *)
and iter_ident (e : exp) : (exp * iter list) option =
  match e.it with
  | IterE (body, (it, [ (x, xs) ])) ->
    let rec ident b x = match b.it with
      | VarE y -> y.it = x.it
      | IterE (b', (_, [ (y, ys) ])) -> (match ys.it with VarE z -> z.it = x.it && ident b' y | _ -> false)
      | _ -> false in
    let rec its b = match b.it with IterE (b', (it, _)) -> it :: its b' | _ -> [] in
    (match xs.it with
     | VarE _ when ident body x -> Some (xs, it :: its body)
     | _ -> None)
  | _ -> None

(* 반복 모양 조건: t+ 는 비어 있지 않음, t^n 은 길이 n.
   맨 바깥 t^n 의 n이 다른 곳에서 묶이지 않으면 n을 길이로 정한다 ("#n" 항목, arg_pats가 마무리).
   안쪽의 변수 n은 ⟪n⟫ 자리표로 두었다가 패턴이 다 묶인 뒤 채운다. *)
and shape_guards sc (v : string) (its : iter list) : (string * string) list =
  let len_of n = match n.it with VarE x -> "⟪" ^ x.it ^ "⟫" | _ -> paren (exp sc n) in
  (* v의 원소들이 rest 모양을 지킨다 *)
  let rec elems v it rest =
    let y = fresh () in
    match inner y rest, it with
    | [], _ -> []
    | deeper, Opt -> [ "∀ " ^ y ^ ", " ^ v ^ " = some " ^ y ^ " → " ^ String.concat " ∧ " deeper ]
    | deeper, _ -> [ "∀ " ^ y ^ " ∈ " ^ v ^ ", " ^ String.concat " ∧ " deeper ]
  and inner v its =
    match its with
    | [] -> []
    | it :: rest ->
      (match it with
       | List1 -> [ v ^ " ≠ []" ]
       | ListN (n, None) -> [ "List.length " ^ paren v ^ " = " ^ len_of n ]
       | ListN (_, Some _) -> unsupported "indexed iteration pattern"
       | _ -> []) @ elems v it rest in
  match its with
  | (ListN ({ it = VarE x; _ }, None) as it) :: rest ->
    ("#" ^ x.it, "List.length " ^ paren v) :: List.map (fun g -> "?", g) (elems v it rest)
  | _ -> List.map (fun g -> "?", g) (inner v its)

and lsig = Some [ "nil", 0; "cons", 2 ]
and osig = Some [ "none", 0; "some", 1 ]

and pats sc (es : exp list) =
  List.fold_left (fun acc e ->
      List.concat_map (fun (ps, sc, ls, ts) ->
          List.map (fun (p, sc', ls', t) -> ps @ [ p ], sc', ls @ ls', ts @ [ t ]) (pat sc e)) acc)
    [ [], sc, [], [] ] es

(* 패턴 마무리: 길이 항목과 자리표 *)
let fill sc' g =
  let rec go g = (match Str.search_forward (Str.regexp "⟪\\([^⟫]*\\)⟫") g 0 with
        | exception Not_found -> g
        | _ ->
          let x = Str.matched_group 1 g in
          if not (List.mem x sc'.pv) then unsupported "length variable %s" x;
          go (Str.replace_first (Str.regexp "⟪\\([^⟫]*\\)⟫") (var_ref sc' x) g)) in
  go g

let finish_pat (ps, sc', ls, ts) =
  let sc', ls = List.fold_left (fun (sc', acc) (n, v) ->
      if String.length n > 1 && n.[0] = '#' then begin
        let x = String.sub n 1 (String.length n - 1) in
        if List.mem x sc'.pv then sc', acc @ [ "?", v ^ " = " ^ var_ref sc' x ]
        else
          let sc'', n' = bind_var sc' x in
          { (with_ty sc'' x (NumT `NatT $ no_region)) with pv = x :: sc'.pv }, acc @ [ n', v ]
      end else if n = "?" || n = "=" then sc', acc @ [ n, fill sc' v ]
      else sc', acc @ [ n, v ]) (sc', []) ls in
  ps, sc', ls, ts

(* 인자 패턴. 타입 인자는 맞춰 볼 수 없으므로 변수일 때만 받고, 그 이름을 매개변수 이름에 잇는다. *)
let arg_pats ?(ns = []) ?(alias = []) sc (args : arg list) =
  let raw n = if String.length n >= 4 && String.sub n 0 2 = "«" then String.sub n 2 (String.length n - 4) else n in
  (* 맨 위 변수 패턴은 새 이름을 만들지 않고 매개변수를 그대로 가리킨다 (의존 타입이 어긋나지 않게) *)
  let top_var a = match a.it with ExpA { it = VarE x; _ } -> Some x | _ -> None in
  let alias i = List.length ns = List.length args && List.nth_opt alias i = Some true in
  let sc, pre = List.fold_left (fun (sc, pre) (i, a) -> match a.it with
      | TypA { it = VarT (x, []); _ } when find_typ x = None && i < List.length ns ->
        { sc with vars = SMap.add (tkey x.it) (raw (List.nth ns i)) sc.vars }, pre
      | TypA _ -> unsupported "type pattern"
      | DefA x when i < List.length ns ->
        { sc with vars = SMap.add ("D:" ^ x.it) (raw (List.nth ns i)) sc.vars }, pre
      | ExpA { it = VarE x; note; _ } when alias i ->
        let p = List.nth ns i in
        if List.mem x.it sc.pv then sc, pre @ [ "?", var_ref sc x.it ^ " = " ^ p ]
        else { (with_ty sc x.it note) with vars = SMap.add x.it (raw p) sc.vars; pv = x.it :: sc.pv }, pre
      | ExpA _ -> sc, pre
      | _ -> unsupported "arg pattern") ({ sc with pv = [] }, []) (List.mapi (fun i a -> i, a) args) in
  let is_hole (i, a) = match a.it with TypA _ | DefA _ -> true | _ -> alias i && top_var a <> None in
  let es = List.filter_map (fun (i, a) -> if is_hole (i, a) then None else match a.it with ExpA e -> Some e | _ -> None)
      (List.mapi (fun i a -> i, a) args) in
  List.map (fun (ps, sc', ls, ts) ->
      let rec weave i args ps ts = match args, ps, ts with
        | [], _, _ -> [], []
        | a :: ar, ps, ts when is_hole (i, a) -> let p, t = weave (i + 1) ar ps ts in "_" :: p, PAny :: t
        | _ :: ar, p1 :: ps, t1 :: ts -> let p, t = weave (i + 1) ar ps ts in p1 :: p, t1 :: t
        | _ -> assert false in
      let ps, ts = weave 0 args ps ts in
      ps, { sc' with pv = [] }, ls, ts) (List.map finish_pat (List.map (fun (ps, sc', ls, ts) -> ps, sc', pre @ ls, ts) (pats sc es)))

(* 쓸모 판정 (Maranget). 행렬 rows에 대해 q가 새로운 값을 잡는가 *)
let rec useful (rows : ptree list list) (q : ptree list) : bool =
  match q with
  | [] -> rows = []
  | q1 :: qr ->
    let spec c a rows = List.filter_map (function
        | PCon (c', _, ps) :: r -> if c' = c then Some (ps @ r) else None
        | PAny :: r -> Some (List.init a (fun _ -> PAny) @ r)
        | [] -> None) rows in
    match q1 with
    | PCon (c, _, ps) -> useful (spec c (List.length ps) rows) (ps @ qr)
    | PAny ->
      let heads = List.filter_map (function PCon (c, sib, ps) :: _ -> Some (c, sib, List.length ps) | _ -> None) rows in
      let sig_ = match heads with (_, Some sib, _) :: _ -> Some sib | _ -> None in
      let complete = match sig_ with
        | Some sib -> List.for_all (fun (c, _) -> List.exists (fun (c', _, _) -> c = c') heads) sib
        | None -> false in
      if complete then
        List.exists (fun (c, a) -> useful (spec c a rows) (List.init a (fun _ -> PAny) @ qr))
          (Option.get sig_)
      else
        useful (List.filter_map (function PAny :: r -> Some r | _ -> None) rows) qr

let exhaustive rows n = not (useful rows (List.init n (fun _ -> PAny)))

let has_guard ls = List.exists (fun (n, _) -> n = "?" || n = "=" || (n <> "" && n.[0] = '@')) ls

let lets ls body =
  if has_guard ls then unsupported "nonlinear pattern here";
  String.concat "" (List.map (fun (n, v) -> "let " ^ n ^ " := " ^ v ^ "; ") ls) ^ body

(* 절 안: 같음 조건은 맞지 않으면 다음 절로 *)
let lets_guarded ~ft ls body =
  List.fold_right (fun (n, v) acc ->
      if n = "?" then "if " ^ v ^ " then " ^ paren acc ^ " else " ^ ft
      else if n = "=" then
        (* 비선형 패턴: 같으면 새 이름을 앞 이름으로 바꿔 놓고 계속한다 (그 이름에 기대는 타입도 맞춰진다) *)
        let h = fresh () in
        "if " ^ h ^ " : " ^ v ^ " then (by subst " ^ h ^ "; exact " ^ paren acc ^ ") else " ^ ft
      else if n <> "" && n.[0] = '@' then
        "(match " ^ v ^ " with | " ^ String.sub n 1 (String.length n - 1) ^ " => " ^ paren acc ^ " | _ => " ^ ft ^ ")"
      else "let " ^ n ^ " := " ^ v ^ "; " ^ acc) ls body

(* ---------- 매개변수 ---------- *)

let rec params sc (ps : param list) : scope * string list * string list =
  List.fold_left (fun (sc, bs, ns) p ->
      match p.it with
      | ExpP (x, t) ->
        let t' = typ sc t in
        let sc', n = bind_var sc x.it in
        with_ty sc' x.it t, bs @ [ "(" ^ n ^ " : " ^ t' ^ ")" ], ns @ [ n ]
      | TypP x ->
        let sc', n = bind_tvar sc x.it in
        sc', bs @ [ "(" ^ n ^ " : Type)" ], ns @ [ n ]
      | DefP (x, ps', t) ->
        (* 함수 매개변수: Option을 돌려주는 함수 (넘겨받는 함수가 부분 함수일 수 있다) *)
        if List.exists (fun p -> match p.it with ExpP _ -> false | _ -> true) ps' then
          unsupported "higher-order def param";
        let sc2, bs2, _ = params sc ps' in
        let ty = String.concat "" (List.map (fun b -> b ^ " → ") bs2) ^ "Option " ^ paren (typ sc2 t) in
        Hashtbl.replace def_params x.it ps';
        let sc', n = bind_var sc x.it in
        let sc' = { sc' with vars = SMap.add ("D:" ^ x.it) n sc'.vars } in
        sc', bs @ [ "(" ^ n ^ " : " ^ ty ^ ")" ], ns @ [ n ]
      | GramP (x, ps', t) ->
        let tys = List.map (fun p -> match p.it with
            | ExpP (_, t) -> typ sc t | _ -> unsupported "higher-order grammar param") ps' in
        let sc', n = bind_var sc x.it in
        let sc' = { sc' with vars = SMap.add ("G:" ^ x.it) (SMap.find x.it sc'.vars) sc.vars;
                             tys = SMap.add ("G:" ^ x.it) t sc'.tys } in
        sc', bs @ [ "(" ^ n ^ " : " ^ String.concat " → " (tys @ [ "List Nat"; typ sc t; "Prop" ]) ^ ")" ], ns @ [ n ])
    (sc, [], []) ps

(* ---------- 조건 ---------- *)

let prem_prop sc (pr : prem) : string =
  match pr.it with
  | IfPr e -> (match pexp sc e with P s -> paren s ^ " = true" | O s -> paren s ^ " = some true")
  | _ -> unsupported "premise %s" (Il.Print.string_of_prem pr)

(* 경우의 필드와 한정 변수를 범위에 넣는다 *)
let case_scope sc (tc : typ) qs =
  let xts = match tc.it with TupT xts -> xts | _ -> [ ("_" $ tc.at, tc) ] in
  let sc', fs = List.fold_left (fun (sc, fs) (x, t) ->
      let t' = typ sc t in
      let sc', n = bind_var sc (if x.it = "_" then "a" else x.it) in
      with_ty sc' x.it t, fs @ [ n, t', t ]) (sc, []) xts in
  let sc'', qbs = List.fold_left (fun (sc, bs) q -> match q.it with
      | ExpP (x, t) -> let t' = typ sc t in let sc', n = bind_var sc x.it in
        with_ty sc' x.it t, bs @ [ "(" ^ n ^ " : " ^ t' ^ ")" ]
      | _ -> unsupported "case quant") (sc', []) qs in
  sc', fs, sc'', qbs

let prems_prop sc qbs prems =
  let body = String.concat " ∧ " (List.map (fun pr -> paren (prem_prop sc pr)) prems) in
  if qbs = [] then body else "∃ " ^ String.concat " " qbs ^ ", " ^ body

(* 경우에 붙은 조건: 값 만들기가 조건을 확인한다 (doc/semantics/il, Step_exp/INJ) *)
let case_ok_defs ~(tname : string) ~(head_bs : string list) ~(head_ns : string list) sc cases =
  String.concat "" (List.filter_map (fun (m, (tc, qs, prems), _) ->
      if prems = [] then None else begin
        let _, fs, sc'', qbs = case_scope sc tc qs in
        let bs = List.map (fun (n, t', _) -> "(" ^ n ^ " : " ^ t' ^ ")") fs in
        let ns = List.map (fun (n, _, _) -> n) fs in
        Some ("\n\ndef " ^ tname ^ "." ^ ctor_name m ^ ".ok?" ^
              String.concat "" (List.map (( ^ ) " ") (head_bs @ bs)) ^ " : Option " ^ paren (app tname head_ns) ^
              " :=\n  if " ^ prems_prop sc'' qbs prems ^ " then some " ^
              paren (app ("@" ^ tname ^ "." ^ ctor_name m) (head_ns @ ns)) ^ " else none")
      end) cases)

(* 적격성 술어: 경우마다 생성자 하나. 필드가 적격하고 경우 조건이 성립하면 적격. *)
let wf_variant ~(tname : string) ~(head_bs : string list) ~(head_ns : string list) sc cases =
  "inductive " ^ tname ^ ".wf" ^ String.concat "" (List.map (( ^ ) " ") head_bs) ^
  " : " ^ app tname head_ns ^ " → Prop" ^
  String.concat "" (List.map (fun (m, (tc, qs, prems), _) ->
      let sc', fs, sc'', qbs = case_scope sc tc qs in
      let hyps = List.filter_map (fun (n, _, t) -> wf_of sc' t n) fs @
                 (if prems = [] then [] else [ prems_prop sc'' qbs prems ]) in
      "\n  | " ^ ctor_name m ^
      String.concat "" (List.map (fun (n, t', _) -> " {" ^ n ^ " : " ^ t' ^ "}") fs) ^ " : " ^
      String.concat "" (List.map (fun h -> paren h ^ " → ") hyps) ^
      app (tname ^ ".wf") (head_ns @ [ app ("@" ^ tname ^ "." ^ ctor_name m) (head_ns @ List.map (fun (n, _, _) -> n) fs) ])) cases)

let wf_struct ~(tname : string) ~(head_bs : string list) ~(head_ns : string list) sc fields =
  let fs = List.mapi (fun i (_, (t, qs, prems), _) ->
      if qs <> [] || prems <> [] then unsupported "struct field premise";
      "f" ^ string_of_int i, typ sc t, t) fields in
  "inductive " ^ tname ^ ".wf" ^ String.concat "" (List.map (( ^ ) " ") head_bs) ^
  " : " ^ app tname head_ns ^ " → Prop" ^
  "\n  | mk" ^ String.concat "" (List.map (fun (n, t', _) -> " {" ^ n ^ " : " ^ t' ^ "}") fs) ^ " : " ^
  String.concat "" (List.filter_map (fun (n, _, t) -> Option.map (fun h -> paren h ^ " → ") (wf_of sc t n)) fs) ^
  app (tname ^ ".wf") (head_ns @ [ app ("@" ^ tname ^ ".mk") (head_ns @ List.map (fun (n, _, _) -> n) fs) ])

(* ---------- 정의 ---------- *)

let ctor_binders sc (tc : typ) =
  match tc.it with
  | TupT xts ->
    let _, bs = List.fold_left (fun (sc, bs) (x, t) ->
        let t' = typ sc t in
        let sc', n = bind_var sc (if x.it = "_" then "a" else x.it) in
        with_ty sc' x.it t, bs @ [ "(" ^ n ^ " : " ^ t' ^ ")" ]) (sc, []) xts in
    bs
  | _ -> [ "(a : " ^ typ sc tc ^ ")" ]

let variant_body sc cases =
  String.concat "" (List.map (fun (m, (tc, _, _), _) ->
      "\n  | " ^ ctor_name m ^ (match ctor_binders sc tc with
        | [] -> "" | bs -> " " ^ String.concat " " bs)) cases)

let struct_body sc fields =
  String.concat "" (List.map (fun (a, (t, _, _), _) ->
      "\n  " ^ field_name a ^ " : " ^ typ sc t) fields)

(* 타입 정의 하나: (정의, 뒤에 붙일 정의, 적격성 술어). in_mutual이면 inductive만 쓴다. *)
let typ_def ~in_mutual (id : id) (ps : param list) (insts : inst list) : string * string * string =
  let sc, bs, ns = params empty_scope ps in
  let head n = n ^ (match bs with [] -> "" | _ -> " " ^ String.concat " " bs) in
  let tn = typ_name id in
  let needs = Hashtbl.mem wf_ids id.it in
  if not (is_family id) then begin
    match insts with
    | [ { it = InstD (_, _, dt); _ } ] ->
      (match dt.it with
       | AliasT t when not in_mutual ->
         "abbrev " ^ head tn ^ " : Type := " ^ typ sc t, "",
         (if not needs then "" else
            "def " ^ tn ^ ".wf" ^ String.concat "" (List.map (( ^ ) " ") bs) ^ " (x : " ^ app tn ns ^ ") : Prop :=\n  " ^
            Option.value ~default:"True" (wf_of sc t "x"))
       | AliasT _ -> unsupported "alias in mutual group"
       | StructT fs ->
         let wf = if needs then wf_struct ~tname:tn ~head_bs:bs ~head_ns:ns sc fs else "" in
         if not in_mutual then "structure " ^ head tn ^ " where" ^ struct_body sc fs, "", wf
         else
           let after = String.concat "\n" (List.map (fun (a, _, _) ->
               "def " ^ tn ^ "." ^ field_name a ^ " : " ^ app tn ns ^ " → _\n  | .mk " ^
               String.concat " " (List.map (fun (b, _, _) -> if b = a then "x" else "_") fs) ^ " => x") fs) in
           "inductive " ^ head tn ^ " where\n  | mk" ^
           String.concat "" (List.map (fun (a, (t, _, _), _) ->
               " (" ^ field_name a ^ " : " ^ typ sc t ^ ")") fs), after, wf
       | VariantT cs ->
         let ok = case_ok_defs ~tname:tn ~head_bs:bs ~head_ns:ns sc cs in
         let wf = if needs then wf_variant ~tname:tn ~head_bs:bs ~head_ns:ns sc cs else "" in
         let ok = if String.length ok >= 2 then String.sub ok 2 (String.length ok - 2) else ok in
         "inductive " ^ head tn ^ " where" ^ variant_body sc cs, ok, wf)
    | _ -> unsupported "type %s" id.it
  end else begin
    if in_mutual then unsupported "family in mutual group";
    let aux = Buffer.create 256 in
    let arms = List.concat (List.mapi (fun k inst ->
        let InstD (qs, iargs, dt) = inst.it in
        let alts = arg_pats empty_scope iargs in
        (* 보조 타입 *)
        (match dt.it with
         | AliasT _ -> ()
         | _ ->
           let qsc, qbs, _ = params empty_scope (inst_params qs) in
           let qns = List.map (fun qp -> match qp.it with ExpP (x, _) -> var_ref qsc x.it | TypP x -> var_ref qsc (tkey x.it) | _ -> "_") (inst_params qs) in
           let hd = inst_name id k ^ (match qbs with [] -> "" | _ -> " " ^ String.concat " " qbs) in
           let wf = if not (deftyp_needs_wf dt) then "" else
               (match dt.it with
                | StructT fs -> wf_struct ~tname:(inst_name id k) ~head_bs:qbs ~head_ns:qns qsc fs
                | VariantT cs -> wf_variant ~tname:(inst_name id k) ~head_bs:qbs ~head_ns:qns qsc cs
                | AliasT _ -> "") ^ "\n\n" in
           (match dt.it with
            | StructT fs -> Buffer.add_string aux ("structure " ^ hd ^ " where" ^ struct_body qsc fs ^ "\n\n" ^ wf)
            | VariantT cs ->
              Buffer.add_string aux ("inductive " ^ hd ^ " where" ^ variant_body qsc cs ^
                                     case_ok_defs ~tname:(inst_name id k) ~head_bs:qbs ~head_ns:qns qsc cs ^ "\n\n" ^ wf)
            | AliasT _ -> ()));
        List.map (fun (ps, psc, ls, _) ->
            let body = match dt.it with
              | AliasT t -> typ psc t
              | _ -> app (inst_name id k) (List.map (fun qp -> match qp.it with
                  | ExpP (x, _) -> var_ref psc x.it | TypP x -> var_ref psc (tkey x.it) | _ -> "_") (inst_params qs)) in
            "\n  | " ^ String.concat ", " ps ^ " => " ^ lets ls body) alts) insts) in
    let wf = if not needs then "" else
        let v = "v" in
        let warms = List.concat (List.mapi (fun k inst ->
            let InstD (qs, iargs, dt) = inst.it in
            List.map (fun (ps, psc, ls, _) ->
                let body = match dt.it with
                  | AliasT t -> Option.value ~default:"True" (wf_of psc t v)
                  | _ when deftyp_needs_wf dt ->
                    app (inst_name id k ^ ".wf") (List.map (fun qp -> match qp.it with
                        | ExpP (x, _) -> var_ref psc x.it | TypP x -> var_ref psc (tkey x.it) | _ -> "_") (inst_params qs) @ [ v ])
                  | _ -> "True" in
                "\n  | " ^ String.concat ", " (ps @ [ v ]) ^ " => " ^ lets ls body) (arg_pats ~ns empty_scope iargs)) insts) in
        "def " ^ tn ^ ".wf" ^ String.concat "" (List.map (( ^ ) " ") bs) ^ " (" ^ v ^ " : " ^ app tn ns ^ ") : Prop :=\n  match " ^
        String.concat ", " (ns @ [ v ]) ^ " with" ^ String.concat "" warms ^
        "\n  | " ^ String.concat ", " (List.map (fun _ -> "_") (ns @ [ v ])) ^ " => True" in
    Buffer.contents aux ^
    "abbrev " ^ head tn ^ " : Type :=\n  match " ^ String.concat ", " ns ^ " with" ^
    String.concat "" arms ^ "\n  | " ^ String.concat ", " (List.map (fun _ -> "_") ns) ^ " => Empty", "", wf
  end

(* `x = e` 꼴 조건에서 아직 묶이지 않은 한정 변수 x를 e로 정한다 (e의 변수는 모두 묶여 있어야 한다) *)
let unbound_var_in (bound : string -> bool) quant_names (a : exp) (b : exp) =
  let ok x = not (bound x.it) && List.mem_assoc x.it quant_names in
  let closed e = Il.Free.Set.for_all bound (Il.Free.free_exp e).varid in
  (* 변수 그 자체, 또는 모양 조건 없는 같은 값 반복 (x*{x <- xs}) *)
  let as_var e = match e.it with
    | VarE x -> Some x
    | IterE _ ->
      (match iter_ident e with
       | Some ({ it = VarE x; _ }, its) when List.for_all (function List | Opt -> true | _ -> false) its -> Some x
       | _ -> None)
    | _ -> None in
  let lhs e = match e.it with
    | TupE es ->
      let xs = List.filter_map (fun e -> match as_var e with Some x when ok x -> Some x | _ -> None) es in
      if List.length xs = List.length es && List.length (List.sort_uniq compare (List.map (fun x -> x.it) xs)) = List.length xs
      then Some xs else None
    | _ -> (match as_var e with Some x when ok x -> Some [ x ] | _ -> None) in
  match lhs a, lhs b with
  | Some xs, _ when closed b -> Some (xs, b)
  | _, Some xs when closed a -> Some (xs, a)
  | _ -> None

let unbound_var sc quant_names a b = unbound_var_in (fun x -> SMap.mem x sc.vars) quant_names a b

(* 등식 조건이 아직 묶이지 않은 한정 변수를 정하는 방법 *)
type binding =
  | BVars of id list * exp      (* x = e, (x, y) = e *)
  | BPat of exp * exp           (* 패턴 = 값: 맞춰 보며 묶는다 *)
  | BUncase of id * mixop * exp (* x.0 = e: x를 만든다 (만들 수 없으면 다음 절) *)

let rec is_pat (e : exp) = match e.it with
  | VarE _ | NumE (`Nat _) | BoolE _ | TextE _ | OptE None -> true
  | SubE ({ it = VarE _; _ }, _, _) -> true
  | SubE ({ it = CaseE _; _ } as c, _, _) -> is_pat c
  | CaseE (_, e1, _) -> is_pat e1
  | TupE es | ListE es -> List.for_all is_pat es
  | OptE (Some e1) -> is_pat e1
  | IterE _ -> iter_ident e <> None
  | CatE ({ it = ListE es; _ }, r) -> List.for_all is_pat es && is_pat r
  | CatE (e1, { it = ListE es; _ }) -> iter_ident e1 <> None && List.for_all is_pat es
  | _ -> false

let binding_of (bound : string -> bool) quant_names (pr : prem) : (binding * string list) option =
  match pr.it with
  | IfPr { it = CmpE (`EqOp, _, a, b); _ } ->
    let fv e = Il.Free.Set.elements (Il.Free.free_exp e).varid in
    let closed e = List.for_all bound (fv e) in
    let try_side p v =
      if not (closed v) then None else
      let ns = List.filter (fun x -> not (bound x)) (fv p) in
      if ns = [] || not (List.for_all (fun x -> List.mem_assoc x quant_names) ns) then None else
      match unbound_var_in bound quant_names p v with
      | Some (xs, _) -> Some (BVars (xs, v), ns)
      | None ->
        (match p.it with
         | ProjE ({ it = UncaseE ({ it = VarE x; _ }, m); _ }, 0) when ns = [ x.it ] -> Some (BUncase (x, m, v), ns)
         | _ when is_pat p -> Some (BPat (p, v), ns)
         | _ -> None) in
    (match try_side a b with Some r -> Some r | None -> try_side b a)
  | _ -> None

(* 조건을 어떤 순서로든 계산할 수 있으므로 (Step_prems/ctx), 등식이 정하는 변수를 모두 모은 뒤
   남는 한정 변수만 추측한다 (MATCH-guess) *)
let guessed_quants sc quant_names prems body =
  let rec fix bound used =
    let rec find i = function
      | [] -> None
      | p :: rest ->
        if List.mem i used then find (i + 1) rest else
        (match binding_of (fun x -> List.mem x bound) quant_names p with
         | Some (_, ns) -> Some (i, ns)
         | None -> find (i + 1) rest) in
    match find 0 prems with
    | Some (i, ns) -> fix (ns @ bound) (i :: used)
    | None -> bound in
  let bound = fix (List.map fst (SMap.bindings sc.vars)) [] in
  let used = List.fold_left (fun acc pr -> Il.Free.union acc (Il.Free.free_prem pr))
      (Il.Free.free_exp body) prems in
  List.filter (fun (x, _) -> not (List.mem x bound) && Il.Free.Set.mem x used.varid) quant_names

(* ---------- 묶는 변수 없는 선택 반복 ----------
   `MUT?`처럼 묶는 변수 없이 쓴 e?{} 는 "있거나 없거나"다. 새 한정 변수 o로 바꾸고
   조건 (o = ε) ∨ (o = ?(e)) 를 붙인다. 반복 안쪽은 건드리지 않는다. *)
let rec map_exp ?(deep = false) (f : exp -> exp option) (e : exp) : exp =
  match f e with
  | Some e' -> e'
  | None ->
    let m = map_exp ~deep f in
    let it = match e.it with
      | VarE _ | BoolE _ | NumE _ | TextE _ -> e.it
      | UnE (o, t, e1) -> UnE (o, t, m e1)
      | BinE (o, t, a, b) -> BinE (o, t, m a, m b)
      | CmpE (o, t, a, b) -> CmpE (o, t, m a, m b)
      | TupE es -> TupE (List.map m es)
      | ProjE (e1, i) -> ProjE (m e1, i)
      | CaseE (op, e1, c) -> CaseE (op, m e1, c)
      | UncaseE (e1, op) -> UncaseE (m e1, op)
      | OptE eo -> OptE (Option.map m eo)
      | TheE e1 -> TheE (m e1)
      | StrE (fs, c) -> StrE (List.map (fun (a, e) -> a, m e) fs, c)
      | DotE (e1, a) -> DotE (m e1, a)
      | CompE (a, b) -> CompE (m a, m b)
      | ListE es -> ListE (List.map m es)
      | LiftE e1 -> LiftE (m e1)
      | MemE (a, b) -> MemE (m a, m b)
      | LenE e1 -> LenE (m e1)
      | CatE (a, b) -> CatE (m a, m b)
      | IdxE (a, b) -> IdxE (m a, m b)
      | SliceE (a, b, c) -> SliceE (m a, m b, m c)
      | UpdE (a, p, b) -> UpdE (m a, p, m b)
      | ExtE (a, p, b) -> ExtE (m a, p, m b)
      | CallE (id, args) -> CallE (id, List.map (map_arg ~deep f) args)
      | IterE (e1, (it, bs)) when deep -> IterE (m e1, (it, List.map (fun (x, e) -> x, m e) bs))
      | IterE (_, (_, _ :: _)) -> e.it
      | IterE (e1, (it, [])) -> IterE (m e1, (it, []))
      | CvtE (e1, a, b) -> CvtE (m e1, a, b)
      | SubE (e1, a, b) -> SubE (m e1, a, b)
    in { e with it }
and map_arg ?(deep = false) f a = match a.it with ExpA e -> { a with it = ExpA (map_exp ~deep f e) } | _ -> a

(* 식 안 모든 부분식의 타입에 나오는 변수 *)
let note_varids (e : exp) : string list =
  let acc = ref [] in
  ignore (map_exp ~deep:true (fun e ->
      acc := Il.Free.Set.elements (Il.Free.free_typ e.note).varid @ !acc; None) e);
  !acc

let rec prem_exps (p : prem) : exp list = match p.it with
  | RulePr (_, args, _, e) -> e :: List.filter_map (fun a -> match a.it with ExpA e -> Some e | _ -> None) args
  | IfPr e -> [ e ]
  | LetPr (_, a, b) -> [ a; b ]
  | ElsePr -> []
  | IterPr (p', (_, bs)) -> prem_exps p' @ List.map snd bs

let map_prem f (p : prem) : prem =
  let it = match p.it with
    | RulePr (id, args, op, e) -> RulePr (id, List.map (map_arg f) args, op, map_exp f e)
    | IfPr e -> IfPr (map_exp f e)
    | LetPr (qs, a, b) -> LetPr (qs, map_exp f a, map_exp f b)
    | ElsePr | IterPr _ -> p.it in
  { p with it }

let opt_counter = ref 0
let lift_free_opts (qs : quant list) (exps : exp list) (prems : prem list) =
  let added = ref [] in
  let f e = match e.it with
    | IterE (e1, (Opt, [])) ->
      incr opt_counter;
      let o = ("o?" ^ string_of_int !opt_counter) $ e.at in
      added := (o, e1, e.note) :: !added;
      Some (VarE o $$ e.at % e.note)
    | _ -> None in
  let exps = List.map (map_exp f) exps in
  let prems = List.map (map_prem f) prems in
  let extra_q = List.rev_map (fun (o, _, t) -> ExpP (o, t) $ o.at) !added in
  let extra_p = List.rev_map (fun (o, e1, t) ->
      let b = BoolT $ o.at in
      let v = VarE o $$ o.at % t in
      let eq x y = CmpE (`EqOp, `BoolT, x, y) $$ o.at % b in
      IfPr (BinE (`OrOp, `BoolT, eq v (OptE None $$ o.at % t), eq v (OptE (Some e1) $$ o.at % t)) $$ o.at % b) $ o.at)
      !added in
  qs @ extra_q, exps, extra_p @ prems

let lift_rule (r : rule) : rule =
  let RuleD (rid, qs, m, e, prems) = r.it in
  let qs, es, prems = lift_free_opts qs [ e ] prems in
  { r with it = RuleD (rid, qs, m, List.hd es, prems) }

let lift_clause (c : clause) : clause =
  let DefD (qs, args, body, prems) = c.it in
  let qs, es, prems = lift_free_opts qs [ body ] prems in
  { c with it = DefD (qs, args, List.hd es, prems) }

(* ---------- 유한 변수 펼치기 ----------
   경우가 몇 개뿐인 열거 타입(Inn, numtype 등)의 한정 변수가 다른 한정 변수의 타입(족 타입의 인자)에
   나오면, 그 변수를 경우마다 값으로 바꾼 사본을 만든다. 변수는 그 값들만 가질 수 있으므로 의미가 같고,
   Lean은 족 타입을 끝까지 계산할 수 있게 된다. *)
let enum_cases (t : typ) : (string * exp) list option =
  match t.it with
  | VarT (id, []) when not (is_family id) ->
    (match find_typ id with
     | Some ([], [ { it = InstD (_, _, { it = VariantT cs; _ }); _ } ])
       when List.for_all (fun (_, (tc, _, prems), _) ->
           prems = [] && (match tc.it with TupT [] -> true | _ -> false)) cs ->
       Some (List.map (fun (m, _, _) ->
           Mixop.to_string m, CaseE (m, TupE [] $$ t.at % (TupT [] $ t.at), Checked) $$ t.at % t) cs)
     | _ -> None)
  | _ -> None

let expand_finite (qs : quant list) (exps : exp list) : (string * quant list * Il.Subst.subst) list =
  let in_notes = List.concat_map note_varids exps in
  let in_types x = List.mem x in_notes || List.exists (fun q -> match q.it with
      | ExpP (y, t) -> y.it <> x && Il.Free.Set.mem x (Il.Free.free_typ t).varid
      | _ -> false) qs in
  let rec go suffix kept subst = function
    | [] -> [ suffix, List.rev kept, subst ]
    | q :: rest ->
      (match q.it with
       | ExpP (x, t) when in_types x.it ->
         (match enum_cases t with
          | Some cs -> List.concat_map (fun (n, c) ->
              go (suffix ^ "_" ^ n) kept (Il.Subst.add_varid subst x c) rest) cs
          | None -> go suffix (q :: kept) subst rest)
       | _ -> go suffix (q :: kept) subst rest)
  in
  List.map (fun (sfx, qs', s) -> sfx, List.map (Il.Subst.subst_param s) qs', s) (go "" [] Il.Subst.empty qs)

let expand_rule (r : rule) : rule list =
  let RuleD (rid, qs, m, e, prems) = r.it in
  List.map (fun (sfx, qs', s) ->
      { r with it = RuleD ((if sfx = "" then rid.it else rid.it ^ sfx) $ rid.at, qs', m,
                           Il.Subst.subst_exp s e, Il.Subst.subst_prems s prems) })
    (expand_finite qs (e :: List.concat_map prem_exps prems))

let expand_clause (c : clause) : clause list =
  let DefD (qs, args, body, prems) = c.it in
  List.map (fun (_, qs', s) ->
      { c with it = DefD (qs', Il.Subst.subst_args s args, Il.Subst.subst_exp s body, Il.Subst.subst_prems s prems) })
    (expand_finite qs (body :: List.filter_map (fun a -> match a.it with ExpA e -> Some e | _ -> None) args
                       @ List.concat_map prem_exps prems))

(* 함수: 절이 모든 경우를 덮고 조건이 없고 몸이 언제나 정의되면 전체 함수.
   아니면 Option을 돌려주고, 절을 차례로 시도한다 (doc/semantics/il, MATCH 규칙):
   맞지 않거나 조건이 거짓이면 다음 절, 조건이나 몸이 정의되지 않으면 전체가 정의되지 않음. *)
(* 재귀 호출이 추측(guessC) 안에 들어가면 partial_fixpoint의 단조성이 성립하지 않는다.
   그런 함수는 종료를 Lean이 확인하는 보통 재귀로 쓴다 (끝나는 함수에서는 최소 고정점과 같다). *)
let guess_used = ref false
let no_fixpoint = ref false

let fun_def ?(recursive = false) ?(force_partial = false) (id : id) (ps : param list) (t : typ) (clauses : clause list) : string =
  if clauses = [] then begin
    let sc, bs, ns = params empty_scope ps in
    let rt = typ sc t in
    match Hashtbl.find_opt builtins id.it with
    | None -> unsupported "declared only"
    | Some BSkip -> unsupported "builtin skipped (unused)"
    | Some BVar ->
      (* 구현이 정하는 값: 클래스 인스턴스 변수. 쓰는 정의는 모두 이 인스턴스를 인자로 받고,
         최상위 정리는 모든 인스턴스에 대해 성립해야 한다 *)
      let cls = q ("$" ^ id.it ^ ".Impl") in
      "class " ^ cls ^ " where\n  val : " ^
      String.concat "" (List.map (fun b -> b ^ " → ") bs) ^ rt ^ "\n" ^
      (* 이름 붙은 타입의 값은 명세에서 그 타입의 조건(relaxed2는 0|1)을 만족한다 *)
      (match bs, t.it with [], VarT _ -> "  wf : " ^ rt ^ ".wf val\n" | _ -> "") ^ "\n" ^
      "variable [" ^ cls ^ "]\n\n" ^
      "def " ^ fun_name id ^ " [i : " ^ cls ^ "]" ^ (match bs with [] -> "" | _ -> " " ^ String.concat " " bs) ^
      " : " ^ rt ^ " := i.val" ^ String.concat "" (List.map (fun n -> " " ^ paren n) ns)
    | Some (BDef (opt, helpers, body)) ->
      (if String.trim helpers = "" then "" else String.trim helpers ^ "\n\n") ^
      "def " ^ fun_name id ^ " : " ^ String.concat "" (List.map (fun b -> b ^ " → ") bs) ^
      (if opt then "Option " ^ paren rt else rt) ^ " :=\n  " ^ String.trim body
  end else
  let clauses = List.concat_map expand_clause (List.map lift_clause clauses) in
  let sc, bs, ns = params empty_scope ps in
  let rt = typ sc t in
  let rows = List.concat_map (fun cl ->
      let DefD (qs, args, body, prems) = cl.it in
      (* 결과 타입이 기대는 매개변수는 맞춰 볼 때 새 이름을 만들지 않는다 *)
      let dep = (Il.Free.free_typ t).varid in
      let alias = List.map (fun p -> match p.it with ExpP (x, _) -> Il.Free.Set.mem x.it dep | _ -> false) ps in
      List.map (fun (ps, psc, ls, ts) -> ps, psc, ls, ts, body, prems, qs) (arg_pats ~ns ~alias sc args)) clauses in
  (* 타입 매개변수는 맞춰 보지 않는다 *)
  let keep = List.map (fun p -> match p.it with TypP _ -> false | _ -> true) ps in
  let sel xs = List.filteri (fun i _ -> List.nth keep i) xs in
  let ns = sel ns in
  (* 결과 타입이 기대는 매개변수: 다음 절 연속에 그 자리의 (정제된) 값을 넘긴다 *)
  let depset = (Il.Free.free_typ t).varid in
  (* 의존이 있으면 다른 매개변수 타입도 따라 바뀌므로 값 매개변수를 모두 넘긴다 *)
  let has_dep = List.exists (fun p -> match p.it with
      | ExpP (x, _) -> Il.Free.Set.mem x.it depset | _ -> false) ps in
  let dep_flags = sel (List.map (fun p -> match p.it with
      | ExpP _ -> has_dep | _ -> false) ps) in
  let dep_bs = List.filteri (fun i _ -> List.nth dep_flags i) (sel bs) in
  let dep_ns = List.filteri (fun i _ -> List.nth dep_flags i) ns in
  let rows = List.map (fun (p, psc, ls, ts, body, prems, qs) -> sel p, psc, ls, sel ts, body, prems, qs) rows in
  let simple = List.for_all (fun (_, psc, ls, _, body, prems, _) ->
      prems = [] && not (has_guard ls) && (match pexp_at psc body t with P _ -> true | O _ -> false)) rows in
  let total = not force_partial && simple && exhaustive (List.map (fun (_, _, _, ts, _, _, _) -> ts) rows) (List.length ns) in
  let sig_ r = "def " ^ fun_name id ^ (match bs with [] -> "" | _ -> " " ^ String.concat " " bs) ^ " : " ^ r ^ " :=" in
  if total then begin
    match ns, rows with
    | [], [ (_, psc, ls, _, body, _, _) ] -> sig_ rt ^ " " ^ lets ls (exp_at psc body t)
    | [], _ -> unsupported "nullary"
    | _ ->
      sig_ rt ^ "\n  match " ^ String.concat ", " ns ^ " with" ^
      String.concat "" (List.map (fun (ps, psc, ls, _, body, _, _) ->
          "\n  | " ^ String.concat ", " ps ^ " => " ^ lets ls (exp_at psc body t)) rows)
  end else begin
    Hashtbl.replace partial_funs id.it ();
    (* 절 하나를, 다음 절로 넘어가는 코드 ft를 받아 옮긴다.
       cps: 바깥 Option R 꼴 (none = 정의되지 않음).
       아니면 추측 안의 Option (Option R) 꼴 (none = 다음 절, some none = 정의되지 않음). *)
    let clause ~(ftf : string list -> string) (ps, psc, ls, _, body, prems, qs) =
      let dep_vals = List.filteri (fun i _ -> List.nth dep_flags i)
          (List.map2 (fun n p -> if p = "_" then n else paren p) ns ps) in
      let ft = ftf dep_vals in
      let quant_names = List.filter_map (fun q -> match q.it with ExpP (x, t) -> Some (x.it, t) | _ -> None) qs in
      let rec chain ~cps ~ft sc prems =
        let bind_o r n k =
          if cps then paren r ^ " >>= fun " ^ n ^ " => " ^ k
          else "(match " ^ r ^ " with | none => some none | some " ^ n ^ " => " ^ k ^ ")" in
        let guard g k = match g with
          | P s -> "if " ^ paren s ^ " = true then " ^ paren k ^ " else " ^ ft
          | O s ->
            let b = fresh () in
            bind_o s b ("if " ^ b ^ " = true then " ^ paren k ^ " else " ^ ft) in
        (* 다음 조건: 원래 순서에서 처음으로 계산할 수 있는 것 *)
        let bound x = SMap.mem x sc.vars in
        let ready p = Il.Free.Set.for_all bound (Il.Free.free_prem p).varid in
        let prems =
          let rec pick before = function
            | [] -> prems
            | p :: after when ready p || binding_of bound quant_names p <> None -> p :: List.rev_append before after
            | p :: after -> pick (p :: before) after in
          pick [] prems in
        match prems with
        | [] -> (match pexp_at sc body t with
            | P b -> if cps then "some " ^ paren b else "some (some " ^ paren b ^ ")"
            | O b -> if cps then b else "some " ^ paren b)
        | { it = ElsePr; _ } :: rest -> chain ~cps ~ft sc rest
        | ({ it = IfPr _; _ } as pr) :: rest when not (ready pr) && binding_of bound quant_names pr <> None ->
          (match binding_of bound quant_names pr with
           | Some (BVars (xs, rhs), _) ->
             let sc', ns' = List.fold_left (fun (sc, ns) x ->
                 let sc', n = bind_var sc x.it in with_ty sc' x.it (List.assoc x.it quant_names), ns @ [ n ]) (sc, []) xs in
             let n = match ns' with [ n ] -> n | _ -> "(" ^ String.concat ", " ns' ^ ")" in
             let xt = match xs with [ x ] -> List.assoc x.it quant_names | _ -> rhs.note in
             (match pexp_at sc rhs xt with
              | P r -> "let " ^ n ^ " := " ^ r ^ "; " ^ chain ~cps ~ft sc' rest
              | O r -> bind_o r n (chain ~cps ~ft sc' rest))
           | Some (BPat (p, v), _) ->
             let alts = List.map finish_pat
                 (pat { sc with pv = List.map fst (SMap.bindings sc.vars) } p) in
             let arms = String.concat "" (List.map (fun (ps, sc', ls, _) ->
                 " | " ^ ps ^ " => " ^ lets_guarded ~ft ls (paren (chain ~cps ~ft { sc' with pv = [] } rest))) alts) ^
                                  " | _ => " ^ ft in
             (match pexp_at sc v p.note with
              | P s -> "(match " ^ s ^ " with" ^ arms ^ ")"
              | O s -> let w = fresh () in bind_o s w ("(match " ^ w ^ " with" ^ arms ^ ")"))
           | Some (BUncase (x, m, v), _) ->
             let xt = List.assoc x.it quant_names in
             let c = CaseE (m, TupE [ v ] $$ v.at % (TupT [ ("_" $ v.at, v.note) ] $ v.at), Unchecked) $$ v.at % xt in
             let sc', n = bind_var sc x.it in
             let sc' = with_ty sc' x.it xt in
             (match pexp_at sc c xt with
              | P r -> "let " ^ n ^ " := " ^ r ^ "; " ^ chain ~cps ~ft sc' rest
              | O r -> "(match " ^ r ^ " with | none => " ^ ft ^ " | some " ^ n ^ " => " ^ chain ~cps ~ft sc' rest ^ ")")
           | None -> assert false)
        | { it = IfPr e; _ } :: rest -> guard (pexp sc e) (chain ~cps ~ft sc rest)
        | { it = RulePr (rid, args, _, e); _ } :: rest ->
          (* 관계 조건: 성립 여부를 고전 논리로 가른다 *)
          let rps, _, rt, _ = match Il.Env.find_opt_rel !env rid with Some r -> r | None -> unsupported "relation %s" rid.it in
          let su = List.fold_left2 (fun s p a -> match p.it, a.it with
              | ExpP (x, _), ExpA e -> Il.Subst.add_varid s x e
              | TypP x, TypA t -> Il.Subst.add_typid s x t
              | _ -> s) Il.Subst.empty rps args in
          let typs = List.map (Il.Subst.subst_typ su) (match rt.it with TupT xts -> List.map snd xts | _ -> [ rt ]) in
          let es = match e.it with TupE es when List.length es = List.length typs -> es | _ when List.length typs = 1 -> [ e ]
                                   | _ -> unsupported "relation args" in
          let ts = args_t sc rps args @ List.map2 (pexp_at sc) es typs in
          let k = chain ~cps ~ft sc rest in
          let rec go acc = function
            | [] -> "if " ^ app (q rid.it) (List.rev acc) ^ " then " ^ paren k ^ " else " ^ ft
            | P s :: r -> go (s :: acc) r
            | O s :: r -> let v = fresh () in bind_o s v (go (v :: acc) r) in
          go [] ts
        | { it = IterPr ({ it = IfPr e; _ }, (it, [ (x, xs) ])); _ } :: rest ->
          (match it with List | Opt -> () | _ -> unsupported "iter prem shape");
          let sc', n = bind_var sc x.it in
          let sc' = with_ty sc' x.it (match (reduce (typ_of sc xs)).it with IterT (t1, _) -> t1 | _ -> unsupported "iter prem") in
          let f = "fun " ^ n ^ " => " ^ (match pexp sc' e with P s -> "some " ^ paren s | O s -> s) in
          let all = match it with Opt -> "optAllM" | _ -> "allM" in
          let g = match pexp sc xs with
            | P l -> O (app all [ f; l ])
            | O l -> O (paren l ^ " >>= " ^ paren (app all [ f ])) in
          guard g (chain ~cps ~ft sc rest)
        | pr :: rest ->
          (* 그 밖의 계산하지 않는 조건 (반복된 관계 조건 등): 성립 여부를 고전 논리로 가른다
             (Step_prems/REL). 정의되지 않는 부분 식이 끼면 IL은 절 전체가 정의되지 않으므로 받지 않는다 *)
          let props = !prem_props_fwd sc pr in
          if List.exists (fun s -> Str.string_match (Str.regexp ".*\\.isSome = true") s 0) props then
            unsupported "partial term in clause premise %s" (Il.Print.string_of_prem pr);
          let c = match props with [] -> "True" | _ -> String.concat " ∧ " (List.map paren props) in
          "if " ^ c ^ " then " ^ paren (chain ~cps ~ft sc rest) ^ " else " ^ ft
      in
      let guessed = guessed_quants psc quant_names prems body in
      if guessed <> [] then guess_used := true;
      let c = match guessed with
        | [] -> chain ~cps:true ~ft psc prems
        | _ ->
          let gsc, gs = List.fold_left (fun (sc, gs) (x, t) ->
              let sc', n = bind_var sc x in with_ty sc' x t, gs @ [ n, t ]) (psc, []) guessed in
          let gty = String.concat " × " (List.map (fun (_, t) -> paren (typ psc t)) gs) in
          let gpat = match gs with [ (n, _) ] -> n | _ -> "(" ^ String.concat ", " (List.map fst gs) ^ ")" in
          let wfs = List.filter_map (fun (n, t) -> wf_of gsc t n) gs in
          let inner = chain ~cps:false ~ft:"none" gsc prems in
          let ok = if wfs = [] then "True" else String.concat " ∧ " (List.map paren wfs) in
          let r = fresh () in
          "(match guessC (fun (g : " ^ gty ^ ") => match g with | " ^ gpat ^ " => " ^ ok ^ ")" ^
          " (fun (g : " ^ gty ^ ") => match g with | " ^ gpat ^ " => " ^ inner ^ ") with | none => " ^ ft ^
          " | some " ^ r ^ " => " ^ r ^ ")"
      in
      (* 이 절이 실제로 맞춰 보는 자리만 *)
      let used = List.filter (fun (_, (_, p)) -> p <> "_") (List.combine dep_flags (List.combine ns ps)) in
      (* 맞지 않을 때: 의존 자리는 이름을 붙여 받아 넘긴다 *)
      let def_pats = List.map (fun (d, _) -> if d then fresh () else "_") used in
      let ft_def =
        let rec go flags ns ps = match flags, ns, ps with
          | f :: fr, n :: nr, p :: pr ->
            let v = if not f then [] else if p = "_" then [ n ] else
                List.nth def_pats (List.length used - List.length (List.filter (fun (_, (_, p)) -> p <> "_")
                    (List.combine fr (List.combine nr pr))) - 1) :: [] in
            v @ go fr nr pr
          | _ -> [] in
        ftf (go dep_flags ns ps) in
      match used with
      | [] -> lets_guarded ~ft ls c
      | _ -> "match " ^ String.concat ", " (List.map (fun (_, (n, _)) -> n) used) ^ " with | " ^
             String.concat ", " (List.map (fun (_, (_, p)) -> p) used) ^
             " => " ^ lets_guarded ~ft ls (paren c) ^
             " | " ^ String.concat ", " def_pats ^ " => " ^ ft_def
    in
    let n = List.length rows in
    let k i = "κ" ^ string_of_int i in
    let ort = "Option " ^ paren rt in
    let lam = "fun " ^ String.concat "" (List.map (fun b -> b ^ " ") dep_bs) ^ "(_ : Unit) => " in
    let call i vs = app (k i) vs ^ " ()" in
    sig_ ort ^
    "\n  let " ^ k n ^ " := " ^ lam ^ "(none : " ^ ort ^ ")" ^
    String.concat "" (List.rev (List.mapi (fun i r ->
        "\n  let " ^ k i ^ " := " ^ lam ^ paren (clause ~ftf:(call (i + 1)) r ^ " : " ^ ort)) rows)) ^
    "\n  " ^ call 0 dep_ns ^ (if recursive && not !no_fixpoint then "\npartial_fixpoint" else "")
  end

(* ---------- 관계 ----------
   관계 하나를 inductive Prop 하나로, 규칙 하나를 생성자 하나로 옮긴다.
   Lean 커널은 ∃, ∧ 안의 재귀 출현을 받지 않으므로, 조건은 모두 `∀ … → …` 꼴 가설 여러 개로 편다. *)

let rel_name (id : id) = q id.it
let rel_arg_typs (t : typ) = match t.it with TupT xts -> List.map snd xts | _ -> [ t ]
let rel_args_of (e : exp) n = match e.it with
  | TupE es when List.length es = n -> es
  | _ when n = 1 -> [ e ]
  | _ -> unsupported "relation args"

(* 부분 식들이 모두 정의될 때 k가 내는 명제들 *)
let with_terms (ts : (term * string) list) (k : string list -> string list) : string list =
  let rec go acc = function
    | [] -> k (List.rev acc)
    | (P s, _) :: rest -> go (s :: acc) rest
    | (O s, t) :: rest ->
      let v = fresh () in
      (paren s ^ ".isSome = true") ::
      List.map (fun c -> "∀ (" ^ v ^ " : " ^ t ^ "), " ^ paren s ^ " = some " ^ v ^ " → " ^ c) (go (v :: acc) rest)
  in go [] ts

let elem_typ sc xs = match (reduce (typ_of sc xs)).it with IterT (t1, _) -> t1 | _ -> unsupported "iter elem"

(* 조건 하나 → 모두 성립해야 하는 명제들 *)
let rec prem_pis ~(else_hyp : unit -> string) sc (pr : prem) : string list =
  match pr.it with
  | IfPr e -> (match pexp sc e with P s -> [ paren s ^ " = true" ] | O s -> [ paren s ^ " = some true" ])
  | LetPr (_, e1, e2) ->
    let t = typ sc e1.note in
    with_terms [ pexp sc e1, t; pexp_at sc e2 e1.note, t ] (fun xs -> [ String.concat " = " xs ])
  | RulePr (rid, args, _, e) ->
    let rps, _, rt, _ = match Il.Env.find_opt_rel !env rid with Some r -> r | None -> unsupported "relation %s" rid.it in
    let typs = rel_arg_typs rt in
    let es = rel_args_of e (List.length typs) in
    let s = List.fold_left2 (fun s p a -> match p.it, a.it with
        | ExpP (x, _), ExpA e -> Il.Subst.add_varid s x e
        | TypP x, TypA t -> Il.Subst.add_typid s x t
        | _ -> s) Il.Subst.empty rps args in
    let typs = List.map (Il.Subst.subst_typ s) typs in
    with_terms (List.map (fun t -> t, "_") (args_t sc rps args) @
                List.map2 (fun e t -> pexp_at sc e t, typ sc t) es typs) (fun xs -> [ app (rel_name rid) xs ])
  | ElsePr -> [ else_hyp () ]
  | IterPr (pr', (it, binds)) ->
    let sc', xs = List.fold_left (fun (sc', acc) (x, src) ->
        let t1 = elem_typ sc src in
        let sc'', n = bind_var sc' x.it in
        with_ty sc'' x.it t1, acc @ [ n, typ sc t1 ]) (sc, []) binds in
    let sc', idx = match it with
      | ListN (_, Some i) -> let sc'', n = bind_var sc' i.it in with_ty sc'' i.it (NumT `NatT $ i.at), Some n
      | _ -> sc', None in
    let body = prem_pis ~else_hyp sc' pr' in
    let len_t = match it with ListN (n, _) -> [ pexp sc n ] | _ -> [] in
    with_terms (List.map (fun t -> t, "Nat") len_t @
                List.map (fun (_, src) -> pexp sc src, typ sc (typ_of sc src)) binds) (fun ss ->
        let n, srcs = match it with ListN _ -> Some (List.hd ss), List.tl ss | _ -> None, ss in
        let pairs = List.combine xs srcs in
        match it with
        | Opt ->
          let same = match srcs with
            | s0 :: rest -> List.map (fun s -> paren s0 ^ ".isSome = " ^ paren s ^ ".isSome") rest
            | [] -> [] in
          same @ List.map (fun c ->
              "∀ " ^ String.concat " " (List.map (fun ((x, t), _) -> "(" ^ x ^ " : " ^ t ^ ")") pairs) ^ ", " ^
              String.concat "" (List.map (fun ((x, _), s) -> paren s ^ " = some " ^ x ^ " → ") pairs) ^ c) body
        | List | List1 | ListN _ ->
          let i = match idx with Some i -> i | None -> fresh () in
          let lens = match srcs, n with
            | s0 :: rest, _ ->
              List.map (fun s -> "List.length " ^ paren s0 ^ " = List.length " ^ paren s) rest @
              (match it, n with
               | List1, _ -> [ paren s0 ^ " ≠ []" ]
               | ListN _, Some n -> [ "List.length " ^ paren s0 ^ " = " ^ paren n ]
               | _ -> [])
            | [], _ -> [] in
          let bound = match srcs, n with
            | s0 :: _, _ -> "List.length " ^ paren s0
            | [], Some n -> paren n
            | [], None -> unsupported "iteration without source" in
          lens @ List.map (fun c ->
              "∀ (" ^ i ^ " : Nat), " ^ i ^ " < " ^ bound ^ " → " ^
              (if pairs = [] then "" else
                 "∀ " ^ String.concat " " (List.map (fun ((x, t), _) -> "(" ^ x ^ " : " ^ t ^ ")") pairs) ^ ", ") ^
              String.concat "" (List.map (fun ((x, _), s) -> paren s ^ "[" ^ i ^ "]? = some " ^ x ^ " → ") pairs) ^ c) body)

let () = prem_props_fwd := prem_pis ~else_hyp:(fun () -> unsupported "otherwise in function")

(* 스텝 규칙 기록 (Base 관계 생성용, design.md 8.8): 관계, 규칙 이름, 묶음, 가정, 결론 인자, 규칙 *)
let last_concl : string list ref = ref []
let last_nhoist = ref 0
let base_log : (string * string * string * string list * string list * rule * int) list ref = ref []
let base_rels = [ "Step_pure"; "Step_read"; "Step" ]

(* 규칙 하나 → 생성자 하나 *)
let rec rule_ctor ~else_hyp sc0 ~rname ~head typs name r =
  (* 끌어올린 변수 이름을 규칙마다 새로 센다: 다른 규칙이 늘어도 이름이 바뀌지 않는다 *)
  counter := 0;
  let (b, hs, concl), obl = with_obligations (fun () -> rule_parts ~else_hyp sc0 ~rname ~head typs r) in
  if List.mem rname base_rels && head = [] then
    base_log := !base_log @ [ rname, name, b, obl @ hs, !last_concl, r, !last_nhoist + List.length (obl @ hs) ];
  "\n  | " ^ name ^ " : " ^ b ^ String.concat "" (List.map (fun h -> paren h ^ " → ") (obl @ hs)) ^ concl

and rule_parts ~else_hyp sc0 ~(rname : string) ~(head : string list) (typs : typ list) (r : rule) =
  let RuleD (_, qs, _, e, prems) = r.it in
  let sc, binders, wfs = List.fold_left (fun (sc, bs, wfs) q -> match q.it with
      | ExpP (x, t) ->
        let t' = typ sc t in
        let sc', n = bind_var sc x.it in
        let sc' = with_ty sc' x.it t in
        sc', bs @ [ "{" ^ n ^ " : " ^ t' ^ "}" ], wfs @ Option.to_list (wf_of sc' t n)
      | _ -> unsupported "rule quant") (sc0, [], []) qs in
  let es = rel_args_of e (List.length typs) in
  let hoist = ref [] in
  let concl = List.map2 (fun e t ->
      match pexp_at sc e t with
      | P s -> s
      | O s when Hashtbl.mem gtab s ->
        (* 검사 붙은 값: 결론에는 값을 그대로 쓰고 검사는 가정으로 붙인다 (뜻이 같다) *)
        let g, v = Hashtbl.find gtab s in
        (match !obligations with Some obl -> obl := !obl @ [ paren g ^ ".isSome = true" ] | None -> ());
        v
      | O s -> let v = fresh () in hoist := !hoist @ [ v, typ sc t, s ]; v) es typs in
  (* otherwise는 결론의 첫 인자(끌어올린 값)에 대해 쓴다 *)
  let hyps = wfs @ List.concat_map (prem_pis ~else_hyp:(fun () -> else_hyp (List.hd concl)) sc) prems in
  last_concl := concl;
  last_nhoist := List.length !hoist;
  (if binders = [] then "" else "∀ " ^ String.concat " " binders ^ ", ") ^
  String.concat "" (List.map (fun (v, t, s) -> "∀ {" ^ v ^ " : " ^ t ^ "}, " ^ paren s ^ " = some " ^ v ^ " → ") !hoist),
  hyps, app rname (head @ concl)

let rule_names rules =
  let seen = Hashtbl.create 16 in
  List.mapi (fun i r ->
      let RuleD (rid, _, _, _, _) = r.it in
      let base = if rid.it = "" || rid.it = "_" then "rule" ^ string_of_int i else rid.it in
      let n = if Hashtbl.mem seen base then base ^ "_" ^ string_of_int i else base in
      Hashtbl.replace seen n (); q (member_name n)) rules

(* 관계 정의: (otherwise 보조 정의들, inductive 본문) *)
let rel_def (id : id) (ps : param list) (t : typ) (rules : rule list) : string * string =
  let sc, bs, ns = params empty_scope ps in
  let typs = rel_arg_typs t in
  let rname = rel_name id in
  let rules = List.concat_map expand_rule (List.map lift_rule rules) in
  let names = rule_names rules in
  let aux = Buffer.create 256 in
  (* 규칙 k의 otherwise 가설 (앞선 규칙의 보조 관계를 만들 때 다시 쓴다) *)
  let else_fns : (int, string -> string) Hashtbl.t = Hashtbl.create 8 in
  let ctors = List.mapi (fun k r ->
      let RuleD (_, _, _, _, prems) = r.it in
      let else_hyp =
        if not (List.exists (fun p -> p.it = ElsePr) prems) then (fun _ -> unsupported "otherwise")
        else begin
          (* otherwise: 앞선 규칙 중 같은 첫 인자(입력)에 적용되는 것이 없다 *)
          let before = List.filteri (fun j _ -> j < k) rules in
          if List.exists (fun r' -> let RuleD (_, _, _, _, ps') = r'.it in
                           List.exists (fun p -> Il.Free.Set.mem id.it (Il.Free.free_prem p).relid) ps') before
          then unsupported "otherwise over recursive rules";
          let an = q (id.it ^ ".else" ^ string_of_int k) in
          let t1 = List.hd typs in
          let ac = List.mapi (fun j r' ->
              let RuleD (rid', qs', m', e', ps') = r'.it in
              let es' = rel_args_of e' (List.length typs) in
              let r1 = { r' with it = RuleD (rid', qs', m', List.hd es', ps') } in
              let eh = match Hashtbl.find_opt else_fns j with
                | Some f -> f | None -> (fun _ -> unsupported "otherwise") in
              rule_ctor ~else_hyp:eh sc ~rname:an ~head:ns [ t1 ] (List.nth names j) r1) before in
          Buffer.add_string aux ("inductive " ^ an ^ String.concat "" (List.map (( ^ ) " ") bs) ^ " : " ^ paren (typ sc t1) ^
                                 " → Prop" ^ String.concat "" ac ^ "\n\n");
          let f lhs = "¬ " ^ app an (ns @ [ lhs ]) in
          Hashtbl.replace else_fns k f; f
        end in
      rule_ctor ~else_hyp sc ~rname ~head:ns typs (List.nth names k) r) rules in
  Buffer.contents aux,
  "inductive " ^ rname ^ String.concat "" (List.map (( ^ ) " ") bs) ^ " : " ^
  String.concat "" (List.map (fun t -> paren (typ sc t) ^ " → ") typs) ^ "Prop" ^ String.concat "" ctors


(* ---------- 문법 ----------
   문법 G : T 를 `inductive G (매개변수) : List Nat → T → Prop` 로 옮긴다. 낱말은 바이트(이진) 또는
   코드 포인트(텍스트)를 Nat으로 쓴다. 생성 규칙 하나가 생성자 하나이고 (선택 `|`은 생성자 여럿으로 편다),
   기호의 나열은 입력의 분할, 반복은 조각 목록으로 쓴다. *)

let gram_ref sc (id : id) =
  match Il.Env.find_opt_gram !env id with
  | Some _ -> q id.it
  | None -> var_ref sc ("G:" ^ id.it)

let rec expand_alts (g : sym) : sym list =
  match g.it with
  | AltG gs -> List.concat_map expand_alts gs
  | SeqG gs ->
    List.map (fun gs' -> { g with it = SeqG gs' })
      (List.fold_right (fun g' acc -> List.concat_map (fun a -> List.map (fun r -> a :: r) acc) (expand_alts g')) gs [ [] ])
  | AttrG (e, g') -> List.map (fun g'' -> { g with it = AttrG (e, g'') }) (expand_alts g')
  | _ -> [ g ]

let gram_result_typ sc (id : id) (args : arg list) : typ =
  match Il.Env.find_opt_gram !env id with
  | Some (ps, t, _) ->
    let s = List.fold_left2 (fun s p a -> match p.it, a.it with
        | ExpP (x, _), ExpA e -> Il.Subst.add_varid s x e
        | TypP x, TypA t -> Il.Subst.add_typid s x t
        | GramP (x, _, _), GramA g -> Il.Subst.add_gramid s x g
        | _ -> s) Il.Subst.empty ps args in
    Il.Subst.subst_typ s t
  | None ->
    (match SMap.find_opt ("G:" ^ id.it) sc.tys with
     | Some t -> t
     | None -> unsupported "grammar param type %s" id.it)

(* 문법 인자 순서: 고정 매개변수(타입, 문법) 먼저, 값 색인 나중 *)
let gram_order (id : id) (xs : string list) : string list =
  match Il.Env.find_opt_gram !env id with
  | Some (ps, _, _) when List.length ps = List.length xs ->
    let is_idx p = match p.it with ExpP _ -> true | _ -> false in
    let pairs = List.combine ps xs in
    List.map snd (List.filter (fun (p, _) -> not (is_idx p)) pairs) @
    List.map snd (List.filter (fun (p, _) -> is_idx p) pairs)
  | _ -> xs

let rec gram_args sc (id : id) (args : arg list) : string list =
  let one a = match a.it with
    | GramA { it = VarG (g, []); _ } -> gram_ref sc g
    | GramA { it = VarG (g, args); _ } -> paren (app (gram_ref sc g) (gram_order g (gram_args sc g args)))
    | GramA _ -> unsupported "grammar argument"
    | _ -> arg sc a in
  match Il.Env.find_opt_gram !env id with
  | Some (ps, _, _) when List.for_all (fun p -> match p.it with GramP _ -> false | _ -> true) ps -> args_at sc ps args
  | _ -> List.map one args

let codes s =
  let rec go i acc =
    if i >= String.length s then List.rev acc else
    let d = String.get_utf_8_uchar s i in
    go (i + Uchar.utf_decode_length d) (string_of_int (Uchar.to_int (Uchar.utf_decode_uchar d)) :: acc) in
  go 0 []

(* 기호 하나가 입력 w에서 성립한다는 가정들 (모두 `∀ … → …` 꼴). attr: 기호의 값이 같아야 할 Lean 식.
   bind t: 타입 t의 새 값을 만든다. 생성자 수준에서는 생성자 변수, 반복 안에서는 원소마다 하나씩인
   목록 변수의 원소다. 그래서 재귀 문법 안에서도 ∃, ∨ 가 필요 없다. *)
let rec sym_hyps ~(bind : string -> string) sc (g : sym) (w : string) (attr : string option) : string list =
  let attr_eq v = match attr with Some a -> [ a ^ " = " ^ v ] | None -> [] in
  match g.it with
  | EpsG -> [ w ^ " = []" ] @ attr_eq "()"
  | NumG n -> [ w ^ " = [" ^ string_of_int n ^ "]" ] @ attr_eq (string_of_int n)
  | TextG s -> [ w ^ " = [" ^ String.concat ", " (codes s) ^ "]" ] @ attr_eq ("\"" ^ String.escaped s ^ "\"")
  | RangeG ({ it = NumG a; _ }, { it = NumG b; _ }) ->
    let c = bind "Nat" in
    [ w ^ " = [" ^ c ^ "]"; string_of_int a ^ " ≤ " ^ c; c ^ " ≤ " ^ string_of_int b ] @ attr_eq c
  | RangeG _ -> unsupported "range"
  | VarG (id, args) ->
    size_vars := (id.it, w) :: !size_vars;
    let v = match attr with Some a -> a | None -> bind (typ sc (gram_result_typ sc id args)) in
    (match Il.Env.find_opt_gram !env id with
     | Some (ps, _, _) when List.for_all (fun p -> match p.it with GramP _ -> false | _ -> true) ps
                            && (try ignore (args_at sc ps args); false with Unsupported _ -> true) ->
       (* 인자가 정의되지 않을 수 있으면, 정의됨을 가정하고 그 값으로 *)
       let ts = args_t sc ps args in
       with_terms (List.map2 (fun t p -> t, (match p.it with ExpP (_, pt) -> typ sc pt | _ -> "_")) ts ps)
         (fun xs -> [ app (gram_ref sc id) (gram_order id xs @ [ w; v ]) ])
     | _ -> [ app (gram_ref sc id) (gram_order id (gram_args sc id args) @ [ w; v ]) ])
  | AttrG (e, g') ->
    let t = match g'.it with
      | VarG (id, args) -> gram_result_typ sc id args
      | _ -> e.note in
    let b, pre = match pexp_at sc e t with
      | P b -> b, []
      | O s -> let v = bind (typ sc t) in v, [ paren s ^ " = some " ^ v ] in
    pre @ attr_eq b @ sym_hyps ~bind sc g' w (Some b)
  | SeqG gs ->
    (* 나열의 값은 () *)
    let ws = List.map (fun _ -> bind "List Nat") gs in
    attr_eq "()" @
    (w ^ " = " ^ (match ws with [] -> "[]" | _ -> String.concat " ++ " ws)) ::
    List.concat (List.map2 (fun g' wi -> sym_hyps ~bind sc g' wi None) gs ws)
  | AltG gs ->
    (* 반복 안의 선택: 고른 갈래의 번호 c *)
    let c = bind "Nat" in
    (c ^ " < " ^ string_of_int (List.length gs)) ::
    List.concat (List.mapi (fun k g' ->
        List.map (fun h -> c ^ " = " ^ string_of_int k ^ " → " ^ h) (sym_hyps ~bind sc g' w attr)) gs)
  | IterG (g', (it, bs)) ->
    let ws = bind "List (List Nat)" in
    let sc', xs = List.fold_left (fun (sc', acc) (x, src) ->
        let t1 = elem_typ sc src in
        let sc'', n = bind_var sc' x.it in
        with_ty sc'' x.it t1, acc @ [ n, typ sc t1 ]) (sc, []) bs in
    let srcs = List.map (fun (_, src) -> match it, pexp sc src with
        | Opt, P s -> "Option.toList " ^ paren s
        | _, P s -> s
        | _, O _ -> unsupported "partial iteration source") bs in
    (* 반복 전체에 값이 붙으면 원소 값들의 목록이다 *)
    let xs, srcs, elem_attr, attr_h = match attr with
      | None -> xs, srcs, None, []
      | Some a ->
        let et = elem_value_typ sc' g' in
        let vs = bind ("List " ^ paren et) in
        let x = fresh () in
        xs @ [ x, et ], srcs @ [ vs ], Some x,
        [ (match it with Opt -> a ^ " = List.head? " ^ vs | _ -> a ^ " = " ^ vs) ] in
    let n = "List.length " ^ ws in
    let wi = fresh () in
    (* 원소 안의 새 값: 원소마다 하나씩인 목록 변수 *)
    let lifted = ref [] in
    let inner_bind t =
      let vs = bind ("List " ^ paren t) in
      let v = fresh () in
      lifted := !lifted @ [ vs, v, t ]; v in
    let body = sym_hyps ~bind:inner_bind sc' g' wi elem_attr in
    let xs = xs @ List.map (fun (_, v, t) -> v, t) !lifted in
    let srcs = srcs @ List.map (fun (vs, _, _) -> vs) !lifted in
    attr_h @ [ w ^ " = List.flatten " ^ ws ] @
    List.map (fun s -> "List.length " ^ paren s ^ " = " ^ n) srcs @
    (match it with
     | Opt -> [ n ^ " ≤ 1" ]
     | List1 -> [ ws ^ " ≠ []" ]
     | ListN (e, None) -> (match pexp sc e with P m -> [ n ^ " = " ^ paren m ] | O m -> [ paren m ^ " = some " ^ paren n ])
     | ListN (_, Some _) -> unsupported "indexed grammar iteration"
     | List -> []) @
    (if body = [] then [] else
       let i = fresh () in
       List.map (fun c ->
           "∀ (" ^ i ^ " : Nat), " ^ i ^ " < " ^ n ^ " → ∀ (" ^ wi ^ " : List Nat)" ^
           String.concat "" (List.map (fun (x, t) -> " (" ^ x ^ " : " ^ t ^ ")") xs) ^ ", " ^
           ws ^ "[" ^ i ^ "]? = some " ^ wi ^ " → " ^
           String.concat "" (List.map2 (fun (x, _) s -> paren s ^ "[" ^ i ^ "]? = some " ^ x ^ " → ") xs srcs) ^ c) body)

(* 기호가 내는 값의 Lean 타입 *)
and elem_value_typ sc (g : sym) : string =
  match g.it with
  | VarG (id, args) -> typ sc (gram_result_typ sc id args)
  | AttrG (e, _) -> typ sc e.note
  | NumG _ | RangeG _ -> "Nat"
  | AltG (g1 :: _) -> elem_value_typ sc g1
  | TextG _ -> "String"
  | SeqG _ | EpsG -> "Unit"
  | _ -> unsupported "value of %s" (Il.Print.string_of_sym g)

let rec prod_ctor ?(pre = "") sc0 ~gname ~head rt name p =
  counter := 0;
  let (b, hs, concl), obl = with_obligations (fun () -> prod_parts sc0 ~gname ~head rt p) in
  "\n  | " ^ name ^ " : " ^ pre ^ b ^ String.concat "" (List.map (fun h -> paren h ^ " → ") (obl @ hs)) ^ concl

and prod_parts sc0 ~(gname : string) ~(head : string list) (rt : typ) (p : prod) =
  let ProdD (qs, g, e, prems) = p.it in
  let qs, es, prems = lift_free_opts qs [ e ] prems in
  let e = List.hd es in
  let sc, binders, wfs = List.fold_left (fun (sc, bs, wfs) q -> match q.it with
      | ExpP (x, t) ->
        let t' = typ sc t in
        let sc', n = bind_var sc x.it in
        let sc' = with_ty sc' x.it t in
        sc', bs @ [ "{" ^ n ^ " : " ^ t' ^ "}" ], wfs @ Option.to_list (wf_of sc' t n)
      | _ -> unsupported "production quant") (sc0, [], []) qs in
  let extra = ref [] in
  let w = fresh () in
  size_vars := [];
  let shs = sym_hyps ~bind:(fun t -> let v = fresh () in extra := !extra @ [ v, t ]; v) sc g w None in
  let hoist = ref [] in
  let v = match pexp_at sc e rt with
    | P s -> s
    | O s -> let v = fresh () in hoist := [ v, typ sc rt, s ]; v in
  let hyps = wfs @ shs @ List.concat_map (prem_pis ~else_hyp:(fun () -> unsupported "otherwise") sc) prems in
  "∀ {" ^ w ^ " : List Nat}" ^
  String.concat "" (List.map (( ^ ) " ") (binders @ List.map (fun (v, t) -> "{" ^ v ^ " : " ^ t ^ "}") !extra)) ^ ", " ^
  String.concat "" (List.map (fun (v, t, s) -> "∀ {" ^ v ^ " : " ^ t ^ "}, " ^ paren s ^ " = some " ^ v ^ " → ") !hoist),
  hyps, app gname (head @ [ w; v ])

let gram_def (id : id) (ps : param list) (t : typ) (prods : prod list) : string =
  let sc, bs, ns = params empty_scope ps in
  let gname = q id.it in
  let prods = List.concat_map (fun p ->
      let ProdD (qs, g, e, prems) = p.it in
      List.map (fun g' -> { p with it = ProdD (qs, g', e, prems) }) (expand_alts g)) prods in
  (* 값 매개변수는 재귀 호출에서 바뀔 수 있으므로 색인으로 둔다. 타입, 문법 매개변수는 고정 매개변수 *)
  let is_idx p = match p.it with ExpP _ -> true | _ -> false in
  let fixed = List.filteri (fun i _ -> not (is_idx (List.nth ps i))) bs in
  let idx = List.filteri (fun i _ -> is_idx (List.nth ps i)) bs in
  let pre = if idx = [] then "" else
      "∀ " ^ String.concat " " (List.map (fun b -> "{" ^ String.sub b 1 (String.length b - 2) ^ "}") idx) ^ ", " in
  let ctors = List.mapi (fun i p -> prod_ctor ~pre sc ~gname ~head:(gram_order id ns) t ("prod" ^ string_of_int i) p) prods in
  "inductive " ^ gname ^ String.concat "" (List.map (( ^ ) " ") fixed) ^ " : " ^
  String.concat "" (List.map (fun b -> b ^ " → ") idx) ^ "List Nat → " ^ paren (typ sc t) ^ " → Prop" ^
  String.concat "" ctors


(* 변환 함수 *)
let coerce_def (id1, id2) =
  let cs1 = variant_cases id1 in
  let cs2 = variant_cases id2 in
  "def " ^ typ_name id1 ^ ".to_" ^ id2.it ^ " : " ^ typ_name id1 ^ " → " ^ typ_name id2 ^
  String.concat "" (List.map (fun (m, (tc, _, _), _) ->
      if not (List.exists (fun (m', _, _) -> Mixop.eq m m') cs2) then unsupported "coerce case";
      let n = match tc.it with TupT xts -> List.length xts | _ -> 1 in
      let xs = List.init n (fun i -> "x" ^ string_of_int i) in
      "\n  | ." ^ ctor_name m ^ String.concat "" (List.map (( ^ ) " ") xs) ^ " => ." ^ ctor_name m ^
      String.concat "" (List.map (( ^ ) " ") xs)) cs1)

(* ---------- 스크립트 ---------- *)

let failed : (string, string) Hashtbl.t = Hashtbl.create 64

let def_ids (d : def) =
  let rec go d = match d.it with
    | TypD (id, _, _) -> [ "t:" ^ id.it ]
    | DecD (id, _, _, _) -> [ "d:" ^ id.it ]
    | RelD (id, _, _, _, _) -> [ "r:" ^ id.it ]
    | GramD (id, _, _, _) -> [ "g:" ^ id.it ]
    | RecD ds -> List.concat_map go ds
    | HintD _ -> []
  in go d

let deps (d : def) =
  let f = Il.Free.free_def d in
  List.map (( ^ ) "t:") (Il.Free.Set.elements f.typid)
  @ List.map (( ^ ) "d:") (Il.Free.Set.elements f.defid)
  @ List.map (( ^ ) "r:") (Il.Free.Set.elements f.relid)
  @ List.map (( ^ ) "g:") (Il.Free.Set.elements f.gramid)

let translate (d : def) : string =
  let join xs = String.concat "" (List.map (fun x -> if x = "" then "" else "\n\n" ^ x) xs) in
  match d.it with
  | TypD (id, ps, insts) ->
    let s, after, wf = typ_def ~in_mutual:false id ps insts in s ^ join [ after; wf ]
  | DecD (id, ps, t, cls) -> fun_def id ps t cls
  | RelD (id, ps, _, t, rules) -> let a, r = rel_def id ps t rules in a ^ r
  | GramD (id, ps, t, prods) -> gram_def id ps t prods
  | RecD ds when List.for_all (fun d -> match d.it with TypD _ -> true | _ -> false) ds ->
    let is_alias d = match d.it with
      | TypD (id, ps, [ { it = InstD (_, _, { it = AliasT t; _ }); _ } ]) when not (is_family id) -> Some (id, ps, t)
      | _ -> None in
    let aliases = List.filter_map is_alias ds in
    List.iter (fun (id, ps, t) -> Hashtbl.replace inline_alias id.it (ps, t)) aliases;
    Fun.protect ~finally:(fun () -> Hashtbl.reset inline_alias) (fun () ->
        let parts = List.filter_map (fun d -> match d.it with
            | TypD (id, ps, insts) when is_alias d = None -> Some (typ_def ~in_mutual:true id ps insts)
            | _ -> None) ds in
        let aparts = List.map (fun (id, ps, t) ->
            Hashtbl.remove inline_alias id.it;
            let r = typ_def ~in_mutual:false id ps [ InstD ([], [], AliasT t $ t.at) $ t.at ] in
            Hashtbl.replace inline_alias id.it (ps, t); r) aliases in
        let wfs = List.filter (( <> ) "") (List.map (fun (_, _, w) -> w) parts) in
        "mutual\n\n" ^ String.concat "\n\n" (List.map (fun (m, _, _) -> m) parts) ^ "\n\nend" ^
        join (List.map (fun (_, a, _) -> a) parts) ^
        join (List.map (fun (m, _, _) -> m) aparts) ^
        (if wfs = [] then "" else "\n\nmutual\n\n" ^ String.concat "\n\n" wfs ^ "\n\nend") ^
        join (List.map (fun (_, _, w) -> w) aparts))
  | RecD [ { it = DecD (id, ps, t, cls); _ } ] ->
    guess_used := false; no_fixpoint := false;
    ignore (fun_def ~recursive:true id ps t cls);
    no_fixpoint := !guess_used;
    let r = fun_def ~recursive:true id ps t cls in
    no_fixpoint := false; r
  | RecD ds when List.for_all (fun d -> match d.it with DecD _ -> true | _ -> false) ds ->
    (* 부분 함수인지는 서로에게 달려 있으므로 변하지 않을 때까지 되풀이한다 *)
    (* 하나라도 부분 함수면 모두 Option으로 (partial_fixpoint는 묶음 전체에 함께 쓴다) *)
    let ids = List.filter_map (fun d -> match d.it with DecD (id, _, _, _) -> Some id.it | _ -> None) ds in
    let gen () =
      let force_partial = List.exists (Hashtbl.mem partial_funs) ids in
      List.map (fun d -> match d.it with
        | DecD (id, ps, t, cls) -> fun_def ~recursive:true ~force_partial id ps t cls
        | _ -> assert false) ds in
    let rec loop () =
      let before = Hashtbl.length partial_funs in
      let out = gen () in
      if Hashtbl.length partial_funs = before then out else loop () in
    guess_used := false; no_fixpoint := false;
    ignore (loop ());
    no_fixpoint := !guess_used;
    let out = loop () in
    no_fixpoint := false;
    "mutual\n\n" ^ String.concat "\n\n" out ^ "\n\nend"
  | RecD ds when List.for_all (fun d -> match d.it with RelD _ -> true | _ -> false) ds ->
    let parts = List.map (fun d -> match d.it with
        | RelD (id, ps, _, t, rules) -> rel_def id ps t rules
        | _ -> assert false) ds in
    String.concat "" (List.map fst parts) ^
    "mutual\n\n" ^ String.concat "\n\n" (List.map snd parts) ^ "\n\nend"
  | RecD [ { it = GramD (id, ps, t, prods); _ } ] -> gram_def id ps t prods
  | RecD ds when List.for_all (fun d -> match d.it with GramD _ -> true | _ -> false) ds ->
    "mutual\n\n" ^ String.concat "\n\n" (List.map (fun d -> match d.it with
        | GramD (id, ps, t, prods) -> gram_def id ps t prods
        | _ -> assert false) ds) ^ "\n\nend"
  | RecD _ -> unsupported "mutual group"
  | HintD _ -> ""

let preamble = {|/- 생성 파일: 손으로 고치지 않는다. (gen/, design.md 8.2)
   원천: WebAssembly/spec specification/wasm-3.0 (SpecTec IL) -/

set_option autoImplicit false
set_option match.ignoreUnusedAlts true
set_option linter.unusedVariables false

noncomputable section
open Classical
namespace Jeongbon.Wasm

/-! ## IL 기본 연산 (spectec/doc/semantics/il/3-primitives, xl/num.ml)
정의되지 않는 경우는 `none`이다. -/

def natSub (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none
def natDiv (a b : Nat) : Option Nat := if b ≠ 0 ∧ a % b = 0 then some (a / b) else none
def natMod (a b : Nat) : Option Nat := if b ≠ 0 then some (a % b) else none
def intDiv (a b : Int) : Option Int := if b ≠ 0 ∧ a.tmod b = 0 then some (a.tdiv b) else none
def intMod (a b : Int) : Option Int := if b ≠ 0 then some (a.tmod b) else none
def intPow (a b : Int) : Option Int := if 0 ≤ b then some (a ^ b.toNat) else none
def ratDiv (a b : Rat) : Option Rat := if b ≠ 0 then some (a / b) else none
def intToNat (i : Int) : Option Nat := if 0 ≤ i then some i.toNat else none
def ratToInt (q : Rat) : Option Int := if q.den = 1 then some q.num else none
def ratToNat (q : Rat) : Option Nat := (ratToInt q).bind intToNat
def listSlice {α : Type} (l : List α) (i n : Nat) : Option (List α) :=
  if i + n ≤ l.length then some ((l.drop i).take n) else none
/-- 옵션 이어 붙이기: 둘 다 있으면 정의되지 않는다 (Step_exp/CAT-opt-bad). -/
def optCat {α : Type} : Option α → Option α → Option (Option α)
  | a, none => some a
  | none, b => some b
  | some _, some _ => none
def optMapM {α β : Type} (f : α → Option β) : Option α → Option (Option β)
  | none => some none
  | some a => (f a).map some
/-- 여러 목록을 함께 도는 반복: 길이가 다르면 정의되지 않는다 (Step_exp/ITER-SUP-bad). -/
def zipMapM2 {α β γ : Type} (f : α → β → Option γ) : List α → List β → Option (List γ)
  | [], [] => some []
  | a :: as, b :: bs => (f a b).bind fun c => (zipMapM2 f as bs).map (c :: ·)
  | _, _ => none
def zipMapM3 {α β γ δ : Type} (f : α → β → γ → Option δ) : List α → List β → List γ → Option (List δ)
  | [], [], [] => some []
  | a :: as, b :: bs, c :: cs => (f a b c).bind fun d => (zipMapM3 f as bs cs).map (d :: ·)
  | _, _, _ => none

/-! ## 함수 절 고르기 (doc/semantics/il, MATCH 규칙)
절 하나의 결과: `none` = 맞지 않거나 조건이 거짓이라 다음 절로, `some none` = 정의되지 않음,
`some (some r)` = 결과 `r`. -/

def guardC {R : Type} (g : Option Bool) (k : Unit → Option (Option R)) : Option (Option R) :=
  match g with
  | none => some none
  | some false => none
  | some true => k ()
/-- 추측 (doc/semantics/il, Step_exp/MATCH-guess): 적격한 값(ok) 중 절을 성공시키는 것이 있으면
그 결과 하나. 없고, 조건을 거짓으로 만드는 추측이 있으면 다음 절로. 그것도 없으면 정의되지 않음. -/
def guessC {G R : Type} (ok : G → Prop) (k : G → Option (Option R)) : Option (Option R) :=
  if h : ∃ r g, ok g ∧ k g = some (some r) then some (some (Classical.choose h))
  else if ∃ g, ok g ∧ k g = none then none
  else some none
def listModify {α : Type} (xs : List α) (i : Nat) (f : α → Option α) : Option (List α) :=
  match xs[i]? with
  | none => none
  | some x => (f x).map fun y => xs.set i y
def listSpliceM {α : Type} (xs : List α) (i n : Nat) (f : List α → Option (List α)) : Option (List α) :=
  if i + n ≤ xs.length then
    (f ((xs.drop i).take n)).bind fun ys =>
      if ys.length = n then some (xs.take i ++ ys ++ xs.drop (i + n)) else none
  else none
/-- 반복 조건: 모두 성립해야 한다. 하나라도 정의되지 않으면 정의되지 않음. -/
def allM {α : Type} (f : α → Option Bool) (xs : List α) : Option Bool :=
  (xs.mapM f).map fun bs => bs.all id
def optAllM {α : Type} (f : α → Option Bool) : Option α → Option Bool
  | none => some true
  | some x => f x
def firstClause {R : Type} : List (Unit → Option (Option R)) → Option R
  | [] => none
  | c :: cs => match c () with
    | some r => r
    | none => firstClause cs

|}

let script (il : script) : string =
  env := Il.Env.env_of_script il;
  compute_wf il;
  List.iter (fun d -> List.iter (fun k ->
      Hashtbl.replace globals (String.sub k 2 (String.length k - 2)) ()) (def_ids d)) il;
  let b = Buffer.create (1 lsl 20) in
  Buffer.add_string b preamble;
  let ok = ref 0 in
  List.iter (fun d ->
      let ids = def_ids d in
      if ids <> [] then begin
        let bad = List.filter (fun k -> Hashtbl.mem failed k && not (List.mem k ids)) (deps d) in
        let name = String.concat ", " ids in
        match
          if bad <> [] then Error ("기대는 정의가 아직: " ^ String.concat ", " bad)
          else begin
            coerce_pending := [];
            try
              let s = translate d in
              let cs = List.rev_map (fun p -> coerce_def p) !coerce_pending in
              Ok (cs, s)
            with Unsupported m -> Error m
          end
        with
        | Ok (cs, s) ->
          List.iter (fun (a, b') -> Hashtbl.replace coerce_done (a.it ^ "<:" ^ b'.it) ()) !coerce_pending;
          List.iter (fun c -> Buffer.add_string b (c ^ "\n\n")) cs;
          Buffer.add_string b (s ^ "\n\n");
          incr ok
        | Error m ->
          List.iter (fun k -> Hashtbl.replace failed k m) ids;
          Buffer.add_string b ("-- 아직: " ^ name ^ " — " ^ String.map (function '\n' -> ' ' | c -> c) m ^ "\n\n")
      end) il;
  Buffer.add_string b "end Jeongbon.Wasm\n";
  Printf.eprintf "번역 %d, 아직 %d\n" !ok (Hashtbl.length failed);
  Buffer.contents b

(* ---------- 명령별 기본 스텝 (무신뢰 생성, design.md 8.8) ----------
   Step_pure, Step_read, Step의 규칙(문맥 규칙과 감싸개 pure/read 제외)을 왼쪽 마지막 명령의
   생성자별로 모아 `Base.K : config → config → Prop`를 만든다. 일반 뒤집기 정리 `step_inv`는
   `(z; V ++ [i])`의 스텝이 앞 값 일부를 벗긴 `BaseOf i` 스텝뿐임을 말한다. *)

let strip_q s =
  let n = String.length s in
  if n >= 4 && String.sub s 0 2 = "«" && String.sub s (n - 2) 2 = "»" then String.sub s 2 (n - 4) else s

let rec last_instr (e : exp) : exp option =
  match e.it with
  | ListE es -> (match List.rev es with x :: _ -> Some x | [] -> None)
  | CatE (e1, e2) ->
    (match e2.it with
     | ListE [] -> last_instr e1
     | _ -> last_instr e2)
  | _ -> None

let instr_key (e : exp) : string option =
  match last_instr e with
  | Some { it = CaseE (m, _, _); _ } -> Some (member_name (Mixop.to_string m))
  | _ -> None

let rule_key (rel : string) (r : rule) : string option =
  let RuleD (_, _, _, e, _) = r.it in
  let es = rel_args_of e 2 in
  let lhs = List.hd es in
  if rel = "Step_pure" then instr_key lhs
  else match lhs.it with
    | CaseE (_, { it = TupE [ _; l ]; _ }, _) -> instr_key l
    | _ -> None

let base_script () : string =
  let b = Buffer.create (1 lsl 20) in
  let add = Buffer.add_string b in
  add {|/- 생성 파일: 손으로 고치지 않는다. (gen/, design.md 8.8) 무신뢰: 아래 정리로 Step과 맞물린다. -/
import Jeongbon.Logic.Inv

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace Jeongbon.Logic
open Jeongbon.Wasm

variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

|};
  let skip = [ "pure"; "read"; "ctxt-instrs" ] in
  let entries = List.filter_map (fun (rel, name, bs, hs, concl, r, n) ->
      let raw = strip_q name in
      if rel = "Step" && List.mem raw skip then None
      else Some (rel, raw, bs, hs, concl, rule_key rel r, n)) !base_log in
  let keys = List.sort_uniq compare (List.filter_map (fun (_, _, _, _, _, k, _) -> k) entries) in
  let hn n = String.concat " " (List.init n (fun j -> "h" ^ string_of_int (j + 1))) in
  let pre rel = match rel with "Step_pure" -> "p_" | "Step_read" -> "r_" | _ -> "s_" in
  let bname k = q ("Base." ^ k) in
  let cname rel raw = q (pre rel ^ raw) in
  let hyps hs = String.concat "" (List.map (fun h -> paren h ^ " → ") hs) in
  (* Base.K *)
  List.iter (fun k ->
      add ("inductive " ^ bname k ^ " : config → config → Prop");
      List.iter (fun (rel, raw, bs, hs, concl, k', _) ->
          if k' = Some k then begin
            let c1 = List.nth concl 0 and c2 = List.nth concl 1 in
            let body = match rel with
              | "Step_pure" ->
                "∀ {z_B : state}, " ^ hyps hs ^ "(state.wf z_B) → (∀ v ∈ " ^ paren c1 ^ ", instr.wf v) → (∀ v ∈ " ^
                paren c2 ^ ", instr.wf v) → " ^ bname k ^ " (@config.«%;%» z_B " ^ paren c1 ^ ") (@config.«%;%» z_B " ^ paren c2 ^ ")"
              | "Step_read" ->
                hyps hs ^ "(state.wf (cfgS " ^ paren c1 ^ ")) → (∀ v ∈ cfgL " ^ paren c1 ^ ", instr.wf v) → (∀ v ∈ " ^
                paren c2 ^ ", instr.wf v) → " ^ bname k ^ " " ^ paren c1 ^ " (@config.«%;%» (cfgS " ^ paren c1 ^ ") " ^ paren c2 ^ ")"
              | _ -> hyps hs ^ bname k ^ " " ^ paren c1 ^ " " ^ paren c2 in
            add ("\n  | " ^ cname rel raw ^ " : " ^ bs ^ body)
          end) entries;
      add "\n\n";
      (* 건전성 *)
      add ("theorem " ^ q ("Base." ^ k ^ ".sound") ^ " {c c' : config} (h : " ^ bname k ^ " c c') : Step c c' := by\n  cases h with");
      List.iter (fun (rel, raw, _, _, _, k', n) ->
          if k' = Some k then
            add ("\n  | " ^ cname rel raw ^ " " ^ hn n ^
                 (match rel with
                  | "Step_pure" -> " w1 w2 w3 => exact Step.pure w1 w2 w3 (Step_pure." ^ q raw ^ " " ^ hn n ^ ")"
                  | "Step_read" -> " w1 w2 w3 => exact Step.read w1 w2 w3 (Step_read." ^ q raw ^ " " ^ hn n ^ ")"
                  | _ -> " => exact Step." ^ q raw ^ " " ^ hn n))) entries;
      add "\n\n") keys;
  (* BaseOf *)
  add "/-- 명령 `i`로 끝나는 왼쪽의 기본 스텝 -/\ndef BaseOf : instr → config → config → Prop";
  List.iter (fun k -> add ("\n  | instr." ^ q k ^ " .. => " ^ bname k)) keys;
  add "\n  | _ => fun _ _ => False\n\n";
  add "theorem baseOf_sound {i : instr} {c c' : config} (h : BaseOf i c c') : Step c c' := by\n  cases i";
  List.iter (fun k -> add ("\n  case " ^ q k ^ " => exact " ^ q ("Base." ^ k ^ ".sound") ^ " h")) keys;
  add "\n  all_goals exact False.elim h\n\n";
  (* 뒤집기: 순수, 읽기 *)
  let escape = "\n    exfalso\n    exact (first_escape hV hT hR (congrArg cfgL hc) (by simp [cfgL]))" in
  let inv_cases rel =
    List.iter (fun (rel', raw, _, _, _, k', n) ->
        if rel' = rel then begin
          match k' with
          | Some k ->
            add ("\n  | " ^ q raw ^ " " ^ hn n ^ " => " ^
                 (if rel = "Step_read" then "\n    have hz0 := congrArg cfgS hc; simp only [cfgS] at hz0; subst hz0" else "") ^
                 "\n    have hlast := congrArg (fun c => (cfgL c).getLast?) hc; simp [cfgL] at hlast; subst hlast" ^
                 "\n    exact " ^ bname k ^ "." ^ cname rel raw ^ " " ^ hn n ^
                 (if rel = "Step_read" then " hz hw2 hw'" else " hz hw hw'"))
          | None -> add ("\n  | " ^ q raw ^ " " ^ hn n ^ " => " ^ escape)
        end) entries in
  add {|set_option maxHeartbeats 0 in
theorem baseOf_pure {z : state} {V l' : List instr} {i : instr} (hV : AllVal V)
    (hT : i ≠ .TRAP) (hR : i ≠ .THROW_REF) (hz : state.wf z) (hw : WfL (V ++ [i])) (hw' : WfL l')
    (h : Step_pure (V ++ [i]) l') : BaseOf i (.«%;%» z (V ++ [i])) (.«%;%» z l') := by
  generalize hc0 : V ++ [i] = l at h hw ⊢
  have hc : config.«%;%» z (V ++ [i]) = config.«%;%» z l := by rw [hc0]
  cases h with|};
  inv_cases "Step_pure";
  add {|

set_option maxHeartbeats 0 in
theorem baseOf_read {z : state} {V l' : List instr} {i : instr} (hV : AllVal V)
    (hT : i ≠ .TRAP) (hR : i ≠ .THROW_REF) (hz : state.wf z) (hw : WfL (V ++ [i])) (hw' : WfL l')
    (h : Step_read (.«%;%» z (V ++ [i])) l') : BaseOf i (.«%;%» z (V ++ [i])) (.«%;%» z l') := by
  have hw2 : ∀ v ∈ cfgL (.«%;%» z (V ++ [i])), instr.wf v := hw
  generalize hc : config.«%;%» z (V ++ [i]) = c at h hw2 ⊢
  cases h with|};
  inv_cases "Step_read";
  (* 일반 뒤집기 *)
  add {|

set_option maxHeartbeats 0 in
/-- 일반 뒤집기: `(z; V ++ [i])`의 스텝은 앞 값 `W`를 벗긴 `BaseOf i` 스텝이다. -/
theorem step_inv {z z' : state} {V l' : List instr} {i : instr} (hV : AllVal V) (hi : isValI i = false)
    (hT : i ≠ .TRAP) (hR : i ≠ .THROW_REF)
    (h : Step (.«%;%» z (V ++ [i])) (.«%;%» z' l')) :
    ∃ W V2 l'', V = W ++ V2 ∧ l' = W ++ l'' ∧ BaseOf i (.«%;%» z (V2 ++ [i])) (.«%;%» z' l'') := by
  generalize hc : config.«%;%» z (V ++ [i]) = c at h
  generalize hc' : config.«%;%» z' l' = c' at h
  cases h with
  | pure w1 w2 w3 hp =>
    injection hc with e1 e2; injection hc' with e3 e4
    subst e2; subst e1; subst e3; subst e4
    exact ⟨[], V, _, by simp, by simp, baseOf_pure hV hT hR w1 w2 w3 hp⟩
  | read w1 w2 w3 hp =>
    injection hc with e1 e2; injection hc' with e3 e4
    subst e2; subst e1; subst e3; subst e4
    exact ⟨[], V, _, by simp, by simp, baseOf_read hV hT hR w1 w2 w3 hp⟩
  | @«ctxt-instrs» z0 vals is is1 z0' is' _ _ _ _ _ _ hs hne =>
    injection hc with e1 hl; injection hc' with e3 e4
    subst e1; subst e3; subst e4
    have ne : vals ≠ [] ∨ is1 ≠ [] := by simpa using hne
    obtain ⟨rfl, hv, V2, rfl, hVe⟩ := ctxt_vi hV hi hl (hasNV_of_step hs) ne
    have hlt : V2.length < V.length := by
      have : 0 < vals.length := by cases vals <;> simp_all
      rw [hVe]; simp; omega
    have hV2 : AllVal V2 := (allVal_append.mp (hVe ▸ hV)).2
    obtain ⟨W, V3, l'', rfl, rfl, hb⟩ := step_inv hV2 hi hT hR hs
    subst hVe
    exact ⟨vals.map val.to_instr ++ W, V3, l'', by simp, by simp, hb⟩|};
  List.iter (fun (rel, raw, _, _, _, k', n) ->
      if rel = "Step" then begin
        match k' with
        | Some k ->
          add ("\n  | " ^ q raw ^ " " ^ hn n ^ " => " ^
               "\n    refine ⟨[], V, l', by simp, by simp, ?_⟩" ^
               "\n    have hlast := congrArg (fun c => (cfgL c).getLast?) hc; simp [cfgL] at hlast; subst hlast" ^
               "\n    rw [hc, hc']; exact " ^ bname k ^ "." ^ cname rel raw ^ " " ^ hn n)
        | None -> add ("\n  | " ^ q raw ^ " " ^ hn n ^ " => " ^ escape)
      end) entries;
  add "\ntermination_by V.length\ndecreasing_by all_goals (simp_wf; assumption)\n\nend Jeongbon.Logic\n";
  Buffer.contents b
