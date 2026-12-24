import Jeongbon.Tool.Export
import Jeongbon.Elab.Host
import Jeongbon.Lib.Wasi
import Jeongbon.Lib.WasiSys
import Jeongbon.Assemble.ImpVerify

/-!
# 바깥을 부르는 함수의 계약 (무신뢰, design.md §8.12의 2와 4)

`jb_fn`의 짝이다. 사람은 계약과, 바깥을 부르는 자리의 증명만 쓴다.

- `jb_io <Ns>.Fn.<이름> (매개변수 …) requires P ensures Q by 전술`: `P`는 `fs m w S args`를, `Q`는 `w' S' vs`까지 쓴다.
  `w`, `w'`은 세상이고, 함수 표가 그대로라는 것은 저절로 더해진다.
- 증명 안에는 부르는 함수마다 계약 `c_<이름>`이 있다. 바깥에 닿는 것은 `hw_step (c_<이름> …)`으로 넘고, 순수한 것은 `hw_go`가 넘는다.
  바깥 함수의 계약은 표(`hostThms`)에서 찾는다. 함수를 더하면 여기에 한 줄 더한다.
  불변식의 정의에 `@[wpe_unfold]`를 붙이면 이을 때 저절로 펼친다.
- `jb_io_module <Ns>`: 모듈 불변식 `<Ns>.J : World → store → Prop`과 `<Ns>.init_ok`에서 `<Ns>.verified`까지.
  export의 계약은 `requires args = … ∧ J w S`, `ensures (명세의 ok) ∧ J w' S'` 꼴이면 저절로 이어진다.
-/

namespace Jeongbon.Tool
open Lean Elab Command Meta Term Tactic
open Jeongbon.Wasm Jeongbon.Rules Jeongbon.Lib Jeongbon.Logic Jeongbon.Assemble

/-- 바깥 함수 하나: 항목 이름, 온 이름, 계약, 인자 타입(`i`는 i32, `l`은 i64), 결과가 있는가.
`thms`는 표(`table`, `sysTable`)마다 다른 계약을 차례로 맞춰 본다. `multi`는 버퍼가 여럿일 때의 계약이며 `c_<이름>_n`이 된다. -/
structure HostThm where
  item : String
  full : String
  thms : List Name
  multi : List Name
  params : String
  res : Bool

def hostThms : List HostThm :=
  [("fd_write", [``Lib.Wasi.fdWrite1, ``Lib.Wasi.fdWriteAny1], [``Lib.Wasi.fdWriteAnyN], "iiii", true),
    ("fd_read", [``Lib.Wasi.fdRead1, ``Lib.Wasi.fdReadAny1], [``Lib.Wasi.fdReadAnyN], "iiii", true),
    ("random_get", [``Lib.Wasi.randomGet1, ``Lib.Wasi.random1], [], "ii", true),
    ("clock_time_get", [``Lib.Wasi.clockTimeGet1, ``Lib.Wasi.clockTime1], [], "ili", true),
    ("args_sizes_get", [``Lib.Wasi.sizesGet1], [], "ii", true),
    ("environ_sizes_get", [``Lib.Wasi.sizesGet1], [], "ii", true),
    ("args_get", [``Lib.Wasi.listGet1], [], "ii", true),
    ("environ_get", [``Lib.Wasi.listGet1], [], "ii", true),
    ("fd_advise", [``Lib.Wasi.fdAdvise1], [], "illi", true),
    ("fd_allocate", [``Lib.Wasi.fdAllocate1], [], "ill", true),
    ("fd_close", [``Lib.Wasi.fdClose1], [], "i", true),
    ("fd_datasync", [``Lib.Wasi.fdDatasync1], [], "i", true),
    ("fd_sync", [``Lib.Wasi.fdSync1], [], "i", true),
    ("fd_fdstat_set_flags", [``Lib.Wasi.fdFdstatSetFlags1], [], "ii", true),
    ("fd_fdstat_set_rights", [``Lib.Wasi.fdFdstatSetRights1], [], "ill", true),
    ("fd_filestat_set_size", [``Lib.Wasi.fdFilestatSetSize1], [], "il", true),
    ("fd_filestat_set_times", [``Lib.Wasi.fdFilestatSetTimes1], [], "illi", true),
    ("fd_renumber", [``Lib.Wasi.fdRenumber1], [], "ii", true),
    ("proc_raise", [``Lib.Wasi.procRaise1], [], "i", true),
    ("sched_yield", [``Lib.Wasi.schedYield1], [], "", true),
    ("sock_shutdown", [``Lib.Wasi.sockShutdown1], [], "ii", true),
    ("path_create_directory", [``Lib.Wasi.pathCreateDirectory1], [], "iii", true),
    ("path_remove_directory", [``Lib.Wasi.pathRemoveDirectory1], [], "iii", true),
    ("path_unlink_file", [``Lib.Wasi.pathUnlinkFile1], [], "iii", true),
    ("path_filestat_set_times", [``Lib.Wasi.pathFilestatSetTimes1], [], "iiiilli", true),
    ("path_link", [``Lib.Wasi.pathLink1], [], "iiiiiii", true),
    ("path_rename", [``Lib.Wasi.pathRename1], [], "iiiiii", true),
    ("path_symlink", [``Lib.Wasi.pathSymlink1], [], "iiiii", true),
    ("clock_res_get", [``Lib.Wasi.clockResGet1], [], "ii", true),
    ("fd_seek", [``Lib.Wasi.fdSeek1], [], "ilii", true),
    ("fd_tell", [``Lib.Wasi.fdTell1], [], "ii", true),
    ("path_open", [``Lib.Wasi.pathOpen1], [], "iiiiillii", true),
    ("sock_accept", [``Lib.Wasi.sockAccept1], [], "iii", true),
    ("fd_fdstat_get", [``Lib.Wasi.fdFdstatGet1], [], "ii", true),
    ("fd_filestat_get", [``Lib.Wasi.fdFilestatGet1], [], "ii", true),
    ("path_filestat_get", [``Lib.Wasi.pathFilestatGet1], [], "iiiii", true),
    ("fd_prestat_get", [``Lib.Wasi.fdPrestatGet1], [], "ii", true),
    ("fd_prestat_dir_name", [``Lib.Wasi.fdPrestatDirName1], [], "iii", true),
    ("fd_readdir", [``Lib.Wasi.fdReaddir1], [], "iiili", true),
    ("path_readlink", [``Lib.Wasi.pathReadlink1], [], "iiiiii", true),
    ("fd_pwrite", [``Lib.Wasi.fdPwrite1], [``Lib.Wasi.fdPwriteN], "iiili", true),
    ("sock_send", [``Lib.Wasi.sockSend1], [``Lib.Wasi.sockSendN], "iiiii", true),
    ("fd_pread", [``Lib.Wasi.fdPread1], [``Lib.Wasi.fdPreadN], "iiili", true),
    ("sock_recv", [``Lib.Wasi.sockRecv1], [], "iiiiii", true),
    ("poll_oneoff", [``Lib.Wasi.pollOneoff1], [], "iiii", true),
    ("proc_exit", [``Lib.Wasi.procExit1], [], "i", false)].map fun (n, t, u, ps, r) => ⟨n, "wasi_snapshot_preview1." ++ n, t, u, ps, r⟩

/-- 등록된 계약: 이름, 깊이, 번호 가정의 수, 부르는 함수들 -/
structure IoInfo where
  name : Name
  height : Nat
  nums : Nat
  callees : List String
  deriving Inhabited

initialize ioExt : SimplePersistentEnvExtension IoInfo (Array IoInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (init := #[]) (· ++ ·) }

/-- 주소 `a`는 바깥 함수 `nm` -/
structure IsHost (names : Nat → Option String) (fs : List funcinst) (m : moduleinst) (a : addr) (nm : String) (ts rs : List valtype) : Prop where
  name : names a = some nm
  ex : ∃ fi, fs[a]? = some fi ∧ HostFacts fi a ts rs
  mem : m.MEMS[0]? = some 0

theorem IsHost.of {names : Nat → Option String} {fs : List funcinst} {m : moduleinst} {a : addr} {nm : String} {ts rs : List valtype} {ims : List String}
    {s : store} (hN : NamesOk ims names) (hS : s.FUNCS = fs) (h : ∃ fi, s.FUNCS[a]? = some fi ∧ HostFacts fi a ts rs) (hm : m.MEMS[0]? = some 0)
    (h1 : ims[a]? = some nm) : IsHost names fs m a nm ts rs :=
  ⟨(hN a (List.getElem?_eq_some_iff.mp h1).1).trans h1, hS ▸ h, hm⟩

syntax (name := jbIo) "jb_io " ident (ppSpace bracketedBinder)* ppLine
  "requires " term ppLine "ensures " term ppLine "by " tacticSeq : command

elab_rules : command
  | `(jbIo| jb_io $x:ident $bs* requires $p ensures $q by $tac) => do
    let n := x.getId
    let ns := nsOf n
    let env ← getEnv
    let sig ← evalSig (n ++ `sig)
    let xs ← binderNames bs
    let i := fun (k : Name) => mkIdentFrom x (`_root_ ++ n ++ k)
    let id := fun (s : String) => mkIdent (.mkSimple s)
    unless env.contains (ns ++ `prog) do throwErrorAt x "명세 {ns}.prog가 보이지 않는다: {ns}.Spec을 import한다"
    let prog := mkIdent (ns ++ `prog)
    let fs := id "fs"; let m := id "m"; let S := id "S"; let args := id "args"; let w := id "w"
    let S' := id "S'"; let vs := id "vs"; let w' := id "w'"; let I := id "I"; let T := id "T"; let ι := id "ι"; let names := id "names"
    let a := id "a"; let d := id "d"; let hd := id "_hd"; let hF := id "_hF"; let hmod := id "_hmod"; let hz := id "hz"
    let mut height := 0
    let mut hyps : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
    let mut eqs : Array Ident := #[]
    for (sp, ks) in sig.nums do
      for (k, j) in ks.zipIdx do
        let h := id s!"_h{sp}{j}"
        let v ← if k == 0 && (sp == "mem" || sp == "g") then `(x0) else `(.«%» $(quote k))
        hyps := hyps.push (← `(bracketedBinder| ($h : $(mkIdent (`Jeongbon.Tool.Ix ++ .mkSimple sp)) $ι $(quote j) = $v)))
        eqs := eqs.push h
    let nums := eqs.size
    let insts : Array (TSyntax `term) := #[← `(($I).nd), ← `(($I).fmadd), ← `(($I).fmin), ← `(($I).fmax), ← `(($I).idot), ← `(($I).idotAdd), ← `(($I).iq15mulr),
      ← `(($I).truncU), ← `(($I).truncS), ← `(($I).swizzle), ← `(($I).laneselect), ← `(($I).rtrunc), mkIdent ``noHost]
    let mut pre : Array (TSyntax `tactic) := #[]
    let mut post : Array (TSyntax `tactic) := #[]
    for ((nm, _, _), j) in sig.callees.zipIdx do
      let y := ns ++ `Fn ++ .mkSimple nm
      let aj := id s!"a{j}"; let hc := id s!"_c{j}"; let hf := id s!"_hf{j}"
      hyps := hyps.push (← `(bracketedBinder| ($hc : IsCallee $ι $fs $m $(quote j) $aj)))
      eqs := eqs.push hf
      pre := pre.push (← `(tactic| obtain ⟨_, _, $hf, _, _, _⟩ := $hc))
      if nm.startsWith "imp_" then
        let s := (nm.drop 4).toString
        let C := id s!"c_{s}"
        let some h := hostThms.find? (·.item == s) | throwErrorAt x "바깥 함수 {s}의 계약이 표(hostThms)에 없다"
        let ts ← h.params.toList.mapM fun c => if c == 'l' then `(valtype.I64) else `(valtype.I32)
        let rs ← if h.res then `([valtype.I32]) else `([])
        hyps := hyps.push (← `(bracketedBinder| ($C : IsHost $names $fs $m $aj $(quote h.full) [$(ts.toArray),*] $rs)))
        let hn := id s!"_hn{j}"; let hh := id s!"_hh{j}"; let hm := id s!"_hm{j}"
        pre := pre.push (← `(tactic| obtain ⟨$hn, ⟨_, _, $hh⟩, $hm⟩ := $C))
        let have1 := fun (D : Ident) (ts : List Name) => do
          let mut alts : Array (TSyntax `Lean.Parser.Tactic.tacticSeq) := #[]
          for t in ts do
            let t := mkIdent t
            alts := alts.push (← `(tacticSeq| have $D := $t (S := $prog) (I := $I) (T := $T) (hW := rfl) (hnm := $hn) (hf := rfl) (hF := $hh) (hm := $hm)))
            alts := alts.push (← `(tacticSeq| have $D := $t (S := $prog) (I := $I) (T := $T) (hW := rfl) (hnm := $hn) (hf := rfl) (hF := $hh)))
          `(tactic| (first $[| $alts]*))
        unless h.multi.isEmpty do
          let D := id s!"c_{s}_n"
          pre := pre.push (← `(tactic| (try ($(← have1 D h.multi):tactic; dsimp only at $D:ident))))
        pre := pre.push (← have1 C h.thms)
        pre := pre.push (← `(tactic| dsimp only at $C:ident))
      else
        let C := id s!"c_{nm}"
        let con := mkIdent (`_root_ ++ y ++ `Con)
        if let some c := (ioExt.getState env).find? (·.name == y) then
          height := max height c.height
          hyps := hyps.push (← `(bracketedBinder| ($C : $con $I $names $fs $m $T $aj)))
          pre := pre.push (← `(tactic| unfold $(mkIdent (y ++ `Con)) at $C:ident))
        else if let some c := conOf? env y then
          if c.trap then throwErrorAt x "{y}는 trap할 수 있다: jb_io는 trap이 없는 계약만 쓴다"
          height := max height c.height
          hyps := hyps.push (← `(bracketedBinder| ($C : ∀ d, ($(quote c.height) ≤ d ∨ $T) → @$con $insts* $fs $m $T d $aj)))
          post := post.push (← `(tactic| replace $C := $C $d (Or.imp_left (fun h => by omega) $hd)))
          post := post.push (← `(tactic| unfold $(mkIdent (y ++ `Con)) at $C:ident))
        else throwErrorAt x "{y}의 계약이 없다 (Proof.lean을 import했는가?)"
    let k := sig.params.length; let r := sig.results.length
    let nCal := sig.callees.length
    let con ← `(HCon $I $prog $names $T $(quote (height + 1)) $a $(quote k) $(quote r)
      (fun $w $S $args => ($S).FUNCS = $fs ∧ $p) (fun $w $S $args $w' $S' $vs => ($S').FUNCS = $fs ∧ $q))
    let con ← if bs.isEmpty then pure con else `(∀ $bs*, $con)
    elabCommand (← `(command| set_option linter.unusedVariables false in
      def $(i `Con) ($I : Impl) ($names : Nat → Option String) ($fs : List funcinst) ($m : moduleinst) ($T : Prop) ($a : addr) : Prop := $con))
    let intr ← if xs.isEmpty then `(tactic| skip) else `(tactic| intro $[$xs]*)
    let as := (Array.range nCal).map fun j => id s!"a{j}"
    let simpEqs ← if eqs.isEmpty then `(tactic| skip) else `(tactic| (try simp only [$[$eqs:ident],*] at *))
    let body : Array (TSyntax `tactic) := #[
      ← `(tactic| obtain ⟨$(id "fi"), $(id "_hfa"), $hmod, $hF⟩ := $hF),
      ← `(tactic| dsimp only [$(mkIdent (n ++ `sig)):ident] at $hF:ident)] ++ pre ++ #[
      ← `(tactic| unfold $(mkIdent (n ++ `Con))), intr,
      ← `(tactic| refine hcon_of_body $hF rfl rfl (fun _ _ _ h => h.1 ▸ $(id "_hfa")) ?_),
      ← `(tactic| rintro $w:ident $S:ident $args:ident $d:ident ⟨_hfs, $(id "_hpre")⟩ - $hd:ident $hz:ident),
      ← `(tactic| subst _hfs)] ++ post ++ #[
      ← `(tactic| jb_open $args),
      ← `(tactic| unfold callFrame $(mkIdent (n ++ `body)) at *),
      ← `(tactic| (try unfold i32c Jeongbon.Wasm.Wasi.i32v at *)),
      ← `(tactic| (try unfold Jeongbon.Lib.Wasi.i64v at *)),
      ← `(tactic| simp only [$hmod:ident] at *), simpEqs,
      ← `(tactic| ($tac))]
    let ab ← if nCal == 0 then pure #[] else pure #[← `(bracketedBinder| {$as* : addr})]
    elabCommand (← `(command|
      set_option maxHeartbeats 0 in
      set_option linter.unusedVariables false in
      theorem $(i `ok) ($ι : Ix) {$I : Impl} {$names : Nat → Option String} {$fs : List funcinst} {$m : moduleinst} {$T : Prop} {$a : addr} $ab*
        ($hF : IsFn $fs $m $a ($(i `ty) $ι) $(i `sig).extra ($(i `body) $ι) $(i `sig).params $(i `sig).results $(i `sig).defaults)
        $hyps* : $(i `Con) $I $names $fs $m $T $a := by
        $[$body]*))
    if (← getEnv).contains (n ++ `ok) then
      modifyEnv (ioExt.addEntry · { name := n, height := height + 1, nums, callees := sig.callees.map (·.1) })

/-- 쓰기를 지나도 남는 사실: 함수 표, 전역, 메모리 길이, 겹치지 않는 자리의 글 -/
syntax "io_mem" : tactic
macro_rules | `(tactic| io_mem) => `(tactic| first
  | (simp only [sgSet_FUNCS, smemSet_FUNCS]; done)
  | (simp only [sgSet_FUNCS, smemSet_FUNCS]; assumption)
  | (refine sgval_sgSet_same ?_; (try simp only [sgval_smemSet]); simp only [*]; rfl)
  | (simp only [sgval_smemSet]; assumption)
  | wpe_mem
  | (simp (disch := wpe_mem) only [wpe_ld]; assumption)
  | (wpe_memok; done)
  | (refine And.intro ?_ ?_ <;> io_mem))

/-! ## 모듈 -/

theorem argsOk_wf {s : store} : ∀ {ts : List valtype} {args : List val}, ArgsOk s args ts → args.length = ts.length ∧ ∀ v ∈ args, val.wf v
  | [], args, h => by rw [argsOk_nil h]; simp
  | t :: ts, args, h => by
    obtain ⟨v, vs, rfl, hv, h2⟩ := argsOk_cons h
    obtain ⟨h3, h4⟩ := argsOk_wf h2
    exact ⟨by simp [h3], by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact val_ok_wf (by assumption); exact h4 x hx⟩

/-- export 하나를 계약에서 -/
theorem ioExport {I : Impl} {S : ImpSpec} {M : module} {J : S.W → store → Prop} {nm : String} {fa : Nat} {ts : List valtype} {h n : Nat} {names : Nat → Option String}
    {Pre : S.W → store → List val → Prop} {Post : S.W → store → List val → S.W → store → List val → Prop} {w : S.W} {s : store} {args : List val} {f0 : frame} {yy : typeuse}
    (hc : HCon I S names (S.mayTrap w nm args) h fa ts.length n Pre Post) (hd : h ≤ S.depth) (hw : store.wf s) (ha : ArgsOk s args ts) (hf : frame.wf f0) (hy : typeuse.wf yy)
    (hp : Pre w s args) (hq : ∀ w' s' vs, Post w s args w' s' vs → S.ok w nm args w' vs ∧ s'.FUNCS = (cS M).FUNCS ∧ J (S.next w nm args w' vs) s') :
    HW I S names (Ft (S.mayTrap w nm args) S.depth) (fun w' => CallPost fun vs s' => S.ok w nm args w' vs ∧ s'.FUNCS = (cS M).FUNCS ∧ J (S.next w nm args w' vs) s')
      w (.«%;%» s f0) (args.map val.to_instr ++ [.«REF.FUNC_ADDR» fa, .CALL_REF yy]) :=
  call_of_hcon hc (argsOk_wf ha).1 hp hw (argsOk_wf ha).2 hd hf hy fun w' s' vs h _ _ => hq w' s' vs h

/-- 계약과 명세의 사이: ∧를 나누고 가정으로 닫는다 -/
macro "jb_io_glue" : tactic => `(tactic| (
  (try simp only [wpe_unfold] at *)
  jb_split
  repeat' (with_reducible apply And.intro)
  all_goals first | assumption | rfl | (simp_all; done)))

open Lean Meta Elab Tactic in
/-- 인자를 타입대로 나눈다 -/
elab "io_split " h:ident : tactic => do
  let g ← getMainGoal
  let f ← g.withContext do pure (← getLocalDeclFromUserName h.getId).fvarId
  replaceMainGoal [← splitArgs g f]

elab "jb_io_module " ns:ident : command => do
  let nsN := ns.getId
  let id := fun (n : Name) => mkIdent (nsN ++ n)
  let rid := fun (n : Name) => mkIdent (`_root_ ++ nsN ++ n)
  let A := fun (n : Name) => id (`Asm ++ n)
  let exs ← evalExports (nsN ++ `Asm ++ `exports)
  let fnames ← evalNames (nsN ++ `Asm ++ `fnames)
  let ims ← liftTermElabM do evalStrings (mkConst (nsN ++ `Asm ++ `imps))
  let names ← liftTermElabM do evalStrings (← mkAppM ``ImpSpec.names #[mkConst (nsN ++ `prog)])
  let M := A `M; let prog := id `prog; let J := id `J; let I := mkIdent `I; let F := id `F; let m := id `m
  let nms := mkIdent `names; let hN := mkIdent `hN; let hS := mkIdent `hS; let hw := mkIdent `hw
  let last := fun (x : Name) => match x with | .str _ s => s | _ => ""
  -- 함수마다 실제 번호로
  for c in (ioExt.getState (← getEnv)).filter fun c => c.name.getPrefix == nsN ++ `Fn do
    let addr := fun (y : String) => do
      if y.startsWith "imp_" then
        let some k := ims.findIdx? fun s => (s.splitOn ".").getLastD "" == (y.drop 4).toString | throwError "{y}가 모듈에 없다"
        return k
      let some (_, k) := fnames.find? (·.1 == y) | throwError "{y}가 모듈에 없다"
      return k
    let fn := fun (y : String) => A (.mkSimple (if y.startsWith "imp_" then y else s!"fn_{y}"))
    let mut args : Array (TSyntax `term) := #[← `(IsFn.of $hS ($(fn (last c.name)) $hS $hw))]
    for _ in [0:c.nums] do args := args.push (← `(rfl))
    for y in c.callees do
      let k ← addr y
      if y.startsWith "imp_" then
        args := args.push (← `(IsCallee.of (k := $(quote k)) (P := fun _ => True) $hS (($(fn y) $hS $hw).imp fun _ h => ⟨h.1, trivial⟩) rfl (by decide) (by kernel_rfl)))
        args := args.push (← `(IsHost.of $hN $hS ($(fn y) $hS $hw) $(A `mem0) rfl))
      else
        args := args.push (← `(IsCallee.of (k := $(quote k)) $hS ($(fn y) $hS $hw) rfl (by decide) (by kernel_rfl)))
        let cy := id (.mkSimple s!"c_{y}")
        args := args.push (← if (conOf? (← getEnv) (nsN ++ `Fn ++ .mkSimple y)).isSome then `(fun _ h => $cy $hS $hw h) else `($cy $I $hN $hS $hw))
    elabCommand (← `(command|
      theorem $(rid (.mkSimple s!"c_{last c.name}")) ($I : Impl) {$nms : Nat → Option String} ($hN : NamesOk $(A `imps) $nms) {s : store} ($hS : s.FUNCS = $F) ($hw : store.wf s) {$(mkIdent `T) : Prop} :
          $(mkIdent (c.name ++ `Con)) $I $nms $F $m $(mkIdent `T) $(quote (← addr (last c.name))) := by
        useI $I, noHost
        exact $(mkIdent (c.name ++ `ok)) $(mkIdent (nsN ++ `Fn ++ `Index ++ .mkSimple (last c.name))) $args*))
  let mut dis ← `(forall_names_nil)
  for nm in names.reverse do
    let some (_, k) := exs.find? (·.1 == nm) | throwError "jb_io_module: export {nm}가 바이너리에 없다"
    let some (fnm, _) := fnames.find? (·.2 == k) | throwError "jb_io_module: {nm}의 함수"
    let thm := .mkSimple s!"{nm}_ok"
    let some con := (← getEnv).find? (nsN ++ `Fn ++ .mkSimple fnm ++ `Con) | throwError "jb_io_module: {nm}의 계약이 없다"
    let np ← liftTermElabM do lambdaTelescope con.value! fun _ b => do
      let mut (b, n) := (b, 0)
      while b.isForall do (b, n) := (b.bindingBody!, n + 1)
      return n
    let holes ← (Array.range np).mapM fun j => `(?$(mkIdent (.mkSimple s!"p{j}")))
    unless (← getEnv).contains (nsN ++ thm) do
      elabCommand (← `(command|
        theorem $(rid thm) ($I : Impl) {$nms : Nat → Option String} {s : store} {w : ($prog).W} {args : List val} {f0 : frame} {yy : typeuse} ($hN : NamesOk $(A `imps) $nms)
            ($hw : store.wf s) ($hS : s.FUNCS = $F) (hJ : $J w s) (hreq : ($prog).req w $(quote nm) args) (hargs : ArgsOk s args (($(A `tys)).getD $(quote k) ([], [])).1)
            (hf : frame.wf f0) (hy : typeuse.wf yy) :
            HW $I $prog $nms (Ft (($prog).mayTrap w $(quote nm) args) ($prog).depth)
              (fun w' => CallPost fun vs s' => ($prog).ok w $(quote nm) args w' vs ∧ s'.FUNCS = $F ∧ $J (($prog).next w $(quote nm) args w' vs) s')
              w (.«%;%» s f0) (args.map val.to_instr ++ [.«REF.FUNC_ADDR» $(quote k), .CALL_REF yy]) := by
          have hargs2 := hargs
          io_split hargs2
          have hc := fun (X : Prop) => $(id (.mkSimple s!"c_{fnm}")) $I $hN $hS $hw ($(mkIdent `T) := X)
          unfold $(mkIdent (nsN ++ `Fn ++ .mkSimple fnm ++ `Con)) at hc
          refine ioExport (M := $M) (J := $J) (hc _ $holes*) (by decide) $hw hargs hf hy ?hp ?hq
          case' hp =>
            have hreq' := hreq
            dsimp only [$prog:ident] at hreq'
            (try dsimp only [$J:ident] at *)
            jb_io_glue
          case' hq =>
            rintro w' s' vs hq
            dsimp only [$prog:ident] at hq ⊢
            (try dsimp only [$J:ident] at *)
            jb_io_glue))
    dis ← `(forall_names_cons ⟨$(quote k), _, _, by kernel_rfl, rfl, fun _ _ _ _ _ _ hN hw hS hJ hr ha hf hy => $(id thm) $I hN hw hS hJ hr ha hf hy⟩ $dis)
  elabCommand (← `(command|
    noncomputable def $(rid `proof) ($I : Impl) : ImpProof $I $M $prog where
      tys := $(A `tys)
      J := $J
      ims := $(A `imps)
      prov := by kernel_rfl
      imsLen := by kernel_rfl
      inst := $(A `inst)
      code := $(A `code)
      bootOk := $(A `bootOk)
      tysOk := $(A `tysOk)
      startWf := by rw [show startInstrs (startOf $M) = [] from rfl]; simp [WfL]
      start := fun _ _ => startI_none rfl ($(id `init_ok) $I)
      exports := $dis))
  elabCommand (← `(command|
    /-- **최종 정리** -/
    theorem $(rid `verified) : Wasm.Verified $(id (`Lock ++ `bytes)) $(id `spec) :=
      impVerified $(A `bytes_eq) $(mkIdent (nsN ++ `Asm ++ `bytes ++ `valid)) $(A `linkOk) fun I => ⟨$(id `proof) I⟩))

end Jeongbon.Tool
