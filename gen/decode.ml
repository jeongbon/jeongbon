(* 정본 디코더 생성기의 분석 (design.md 8.2 "디코드와 검증 규칙")
   문법마다 빈 유도 가능성(nullable)과 첫 바이트 집합(FIRST)을 고정점으로 구하고,
   생성 규칙들이 첫 바이트로 갈리는지(LL(1)) 보고한다. *)

open Il.Ast
open Util.Source

module IS = Set.Make (Int)

let all_bytes = IS.of_list (List.init 256 Fun.id)

(* 문법 이름 → (매개변수, 생성 규칙) *)
let grams : (string, param list * prod list) Hashtbl.t = Hashtbl.create 128

(* 문법 매개변수 대입: 문법 인자만 다룬다 (값 인자는 FIRST에 영향 없음으로 본다) *)
type env = (string * sym) list

let rec subst (e : env) (g : sym) : sym =
  match g.it with
  | VarG (id, []) when List.mem_assoc id.it e -> List.assoc id.it e
  | VarG (id, args) ->
    { g with it = VarG (id, List.map (fun a -> match a.it with
        | GramA g' -> { a with it = GramA (subst e g') }
        | _ -> a) args) }
  | SeqG gs -> { g with it = SeqG (List.map (subst e) gs) }
  | AltG gs -> { g with it = AltG (List.map (subst e) gs) }
  | IterG (g', ie) -> { g with it = IterG (subst e g', ie) }
  | AttrG (x, g') -> { g with it = AttrG (x, subst e g') }
  | RangeG (a, b) -> { g with it = RangeG (subst e a, subst e b) }
  | _ -> g

(* 인스턴스 열쇠: 문법 인자만 본 이름 *)
let rec key (g : sym) : string =
  match g.it with
  | VarG (id, args) ->
    let gs = List.filter_map (fun a -> match a.it with GramA g' -> Some (key g') | _ -> None) args in
    if gs = [] then id.it else id.it ^ "(" ^ String.concat "," gs ^ ")"
  | _ -> Il.Print.string_of_sym g

(* 인스턴스의 생성 규칙 몸체들 (문법 인자 대입 후) *)
let bodies (g : sym) : sym list =
  match g.it with
  | VarG (id, args) ->
    (match Hashtbl.find_opt grams id.it with
     | None -> []
     | Some (ps, prods) ->
       let e = List.concat (List.map2 (fun p a -> match p.it, a.it with
           | GramP (x, _, _), GramA g' -> [ x.it, g' ]
           | _ -> []) ps (if List.length args = List.length ps then args else List.map (fun _ -> args |> List.hd) ps)) in
       List.map (fun p -> let ProdD (_, s, _, _) = p.it in subst e s) prods)
  | _ -> []

let nullable : (string, bool) Hashtbl.t = Hashtbl.create 128
let first : (string, IS.t) Hashtbl.t = Hashtbl.create 128
let insts : (string, sym) Hashtbl.t = Hashtbl.create 128
let changed = ref true

let rec null_of (g : sym) : bool =
  match g.it with
  | EpsG -> true
  | NumG _ | RangeG _ -> false
  | TextG s -> s = ""
  | VarG _ ->
    let k = key g in
    if not (Hashtbl.mem insts k) then (Hashtbl.replace insts k g; changed := true);
    Option.value (Hashtbl.find_opt nullable k) ~default:false
  | SeqG gs -> List.for_all null_of gs
  | AltG gs -> List.exists null_of gs
  | IterG (g', (it, _)) -> (match it with List1 -> null_of g' | ListN _ -> true | _ -> true)
  | AttrG (_, g') -> null_of g'

let rec first_of (g : sym) : IS.t =
  match g.it with
  | EpsG -> IS.empty
  | NumG n -> IS.singleton n
  | TextG s -> if s = "" then IS.empty else IS.singleton (Char.code s.[0])
  | RangeG ({ it = NumG a; _ }, { it = NumG b; _ }) -> IS.of_list (List.init (b - a + 1) (fun i -> a + i))
  | RangeG _ -> all_bytes
  | VarG _ -> Option.value (Hashtbl.find_opt first (key g)) ~default:IS.empty
  | SeqG gs ->
    let rec go = function
      | [] -> IS.empty
      | g' :: rest -> if null_of g' then IS.union (first_of g') (go rest) else first_of g' in
    go gs
  | AltG gs -> List.fold_left (fun s g' -> IS.union s (first_of g')) IS.empty gs
  | IterG (g', _) -> first_of g'
  | AttrG (_, g') -> first_of g'

(* 도달하는 인스턴스를 모두 등록한다 *)
let rec register (g : sym) : unit =
  match g.it with
  | VarG (_, args) ->
    let k = key g in
    if not (Hashtbl.mem insts k) then begin
      Hashtbl.replace insts k g;
      List.iter (fun a -> match a.it with GramA g' -> register g' | _ -> ()) args;
      List.iter register (bodies g)
    end
  | SeqG gs | AltG gs -> List.iter register gs
  | IterG (g', _) | AttrG (_, g') -> register g'
  | RangeG (a, b) -> register a; register b
  | _ -> ()

let analyse () =
  changed := true;
  while !changed do
    changed := false;
    let ks = Hashtbl.fold (fun k g acc -> (k, g) :: acc) insts [] in
    List.iter (fun (k, g) ->
        let bs = bodies g in
        let n = List.exists null_of bs in
        let f = List.fold_left (fun s b -> IS.union s (first_of b)) IS.empty bs in
        if Hashtbl.find_opt nullable k <> Some n then (Hashtbl.replace nullable k n; changed := true);
        (match Hashtbl.find_opt first k with
         | Some f' when IS.equal f f' -> ()
         | _ -> Hashtbl.replace first k f; changed := true)) ks
  done

let show s =
  let l = IS.elements s in
  if List.length l > 12 then Printf.sprintf "{%d개}" (List.length l)
  else "{" ^ String.concat "," (List.map string_of_int l) ^ "}"

let report (il : script) =
  List.iter (fun d -> match d.it with
      | GramD (id, ps, _, prods) -> Hashtbl.replace grams id.it (ps, prods)
      | RecD ds -> List.iter (fun d -> match d.it with
          | GramD (id, ps, _, prods) -> Hashtbl.replace grams id.it (ps, prods) | _ -> ()) ds
      | _ -> ()) il;
  let root = { it = VarG ("Bmodule" $ no_region, []); at = no_region; note = () } in
  register root;
  analyse ();
  (* 갈래 충돌: 같은 인스턴스 안에서 FIRST가 겹치거나, 빈 유도가 둘 이상 *)
  let ks = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) insts []) in
  List.iter (fun k ->
      let g = Hashtbl.find insts k in
      let bs = bodies g in
      let fs = List.map first_of bs in
      let ns = List.filter null_of bs in
      let clash = ref [] in
      List.iteri (fun i fi -> List.iteri (fun j fj ->
          if i < j && not (IS.is_empty (IS.inter fi fj)) then
            clash := Printf.sprintf "%d/%d%s" i j (show (IS.inter fi fj)) :: !clash) fs) fs;
      Printf.printf "%s: 규칙 %d, 빈유도 %b, FIRST %s%s%s\n" k (List.length bs)
        (Hashtbl.find nullable k) (show (Hashtbl.find first k))
        (if List.length ns > 1 then Printf.sprintf ", 빈유도 규칙 %d개" (List.length ns) else "")
        (if !clash = [] then "" else ", 겹침 " ^ string_of_int (List.length !clash) ^ " " ^
                                       String.concat " " (List.filteri (fun i _ -> i < 6) (List.rev !clash))))
    ks
