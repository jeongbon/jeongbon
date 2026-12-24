# 모듈 디코드 건전성 정리(snd_decodeModule) 생성(무신뢰). 출력을 Jeongbon/Decode/SndMod.lean 끝에 붙인다.
import re,sys
L=[l for l in open('Jeongbon/Trusted/Wasm/Spec.lean').read().split('\n') if l.startswith('inductive Bmodule ')]
import subprocess
src=open('Jeongbon/Trusted/Wasm/Spec.lean').read().split('\n')
i=[k for k,l in enumerate(src) if l.startswith('inductive Bmodule ')][0]
prod=src[i+1]
binders=re.findall(r'\{([^{}:]*) : ',prod)
# 섹션: (번호, 파서식, 건전성 람다, 빈 목록 W, 섹션 래퍼)
SEC=[(1,'tys','fun h hs => snd_list\' (fun h hs => snd_Btype h hs) h hs'),
     (2,'ims','fun h hs => snd_list\' (fun h hs => snd_Bimport h hs) h hs'),
     (3,'xs','fun h hs => snd_list\' (fun h hs => snd_Btypeidx h hs) h hs'),
     (4,'tabs','fun h hs => snd_list\' (fun h hs => snd_Btable h hs) h hs'),
     (5,'mems','fun h hs => snd_list\' (fun h hs => snd_Bmem h hs) h hs'),
     (13,'tags','fun h hs => snd_list\' (fun h hs => snd_Btag h hs) h hs'),
     (6,'globs','fun h hs => snd_list\' (fun h hs => snd_Bglobal h hs) h hs'),
     (7,'exs','fun h hs => snd_list\' (fun h hs => snd_Bexport h hs) h hs'),
     (8,'sts','fun h hs => snd_Bstart h hs'),
     (9,'els','fun h hs => snd_list\' (fun h hs => snd_Belem h hs) h hs'),
     (12,'dcs','fun h hs => snd_Bdatacnt h hs'),
     (10,'codes','fun h hs => snd_list\' (fun h hs => snd_BcodeS h hs) h hs'),
     (11,'datas','fun h hs => snd_list\' (fun h hs => snd_Bdata h hs) h hs')]
n=len(SEC)
val={'v16':'b','«type*»':'tys','«import*»':'ims','«tag*»':'tags','«global*»':'globs','«mem*»':'mems',
 '«table*»':'tabs','«func*»':'(List.zipWith (fun x c => func.FUNC x c.1 c.2) xs codes)','«data*»':'datas',
 '«elem*»':'els','«start?»':'st','«export*»':'exs','«typeidx*»':'xs','«n?»':'(dopt.map u32v)',
 '«expr*»':'(codes.map Prod.snd)','«local**»':'(codes.map Prod.fst)','v17':'bm','v18':'bv','v46':'u0','v47':'u1',
 'v126':'dopt','v135':'codes','v149':'m'}
# v19..v45: 그룹 g의 사용자 정의 바이트, 섹션 k의 바이트
for j in range(27):
    v='v%d'%(19+j)
    val[v]=('(ws%d.flatten)'%(j//2)) if j%2==0 else 'b%d'%(j//2+1)
# 그룹 변수 (flat, ws, us) 순서대로 나타나는 이름
rest=[b for b in binders if b not in val]
# rest: v48 v49 v51 | v54 | v55 v56 v58 | v61 | ...
g=0;k=0;idx=0
while idx<len(rest):
    val[rest[idx]]='(ws%d.flatten)'%g; val[rest[idx+1]]='ws%d'%g; val[rest[idx+2]]='us%d'%g
    idx+=3; g+=1
    if idx<len(rest):
        val[rest[idx]]='b%d'%(k+1); idx+=1; k+=1
assert all(b in val for b in binders), [b for b in binders if b not in val]
o=[]
o.append('''import Jeongbon.Decode.SndModH

/-! # 모듈 디코드의 건전성 (생성됨: gen/sndmod.py, 무신뢰)

`decodeModule b = some m`이면 `Bmodule b m`이다. 완전성·유일성(`Module.lean`)과 합치면 디코드 결과는
바이트의 유일한 모듈이다(`decode_spec`). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Jeongbon.Decode
open Jeongbon.Wasm

def u32v : u32 → Nat
  | .«%» k => k

theorem mem_zipWith' {α β γ : Type} {f : α → β → γ} : ∀ {l1 : List α} {l2 : List β} {z : γ},
    z ∈ List.zipWith f l1 l2 → ∃ a ∈ l1, ∃ b ∈ l2, z = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l1, b :: l2, z, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, b, by simp, rfl⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_zipWith' h
      exact ⟨x, by simp [hx], y, by simp [hy], rfl⟩

theorem AllB_of_eq {s a r : List Nat} (h : s = a ++ r) (hs : AllB s) : AllB r := by subst h; exact hs.right

theorem zip_codes : ∀ (cs : List code),
    zipMapM2 (fun expr' «local*» => some («local*», expr')) (cs.map Prod.snd) (cs.map Prod.fst) = some cs
  | [] => rfl
  | c :: cs => by simp [zipMapM2, zip_codes cs]

theorem dcnt_opt {b : List Nat} {dcs : List u32} (h : Bsection_ u32 Bdatacnt 12 b dcs) :
    ∃ d, «$opt_» u32 dcs = some d := by
  cases h with
  | prod0 _ _ _ _ _ _ _ _ h9 _ =>
    cases h9 with
    | prod0 h1 _ _ =>
      simp only [bind_some_eq] at h1
      obtain ⟨_, _, h1⟩ := h1
      simp only [Option.some.injEq] at h1
      subst h1
      exact ⟨_, rfl⟩
  | prod1 _ => exact ⟨none, rfl⟩

theorem opt_mem {α : Type} {l : List α} {x : α} (h : «$opt_» α l = some (some x)) : x ∈ l := by
  match l, h with
  | [], h => simp [«$opt_»] at h
  | [y], h => simp [«$opt_»] at h; simp [h]
  | _ :: _ :: _, h => simp [«$opt_»] at h

theorem opt_none {α : Type} {l : List α} (h : «$opt_» α l = some none) : l = [] := by
  match l, h with
  | [], _ => rfl
  | [y], h => simp [«$opt_»] at h
  | _ :: _ :: _, h => simp [«$opt_»] at h

/-- 모듈 디코드의 건전성: 디코드 결과는 바이트의 모듈 유도다. -/
theorem snd_decodeModule {b : List Nat} {m : module} (h : decodeModule b = some m) (hb : AllB b) : Bmodule b m := by
  unfold decodeModule at h
  split at h
  rotate_left; · cases h
  rename_i m' hp
  cases h
  generalize b.length + 1 = F at hp
  unfold pmoduleS pmoduleQ at hp
  split at hp
  rotate_left; · cases hp
  rename_i t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 s13 eA
  split at hp
  rotate_left; · cases hp
  rename_i codes s14 eC
  split at hp
  rotate_left; · cases hp
  rename_i datas s15 eD
  split at hp
  rotate_left; · cases hp
  rename_i st eS
  simp only [] at hp
  split at hp
  rotate_left; · cases hp
  rename_i hcond
  split at hp
  rotate_left; · cases hp
  rename_i m hok
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, hend⟩ := hp
  unfold pmoduleA at eA
  split at eA
  rotate_left; · cases eA
  rename_i u0 s1 e0
  split at eA
  rotate_left; · cases eA
  rename_i u1 s2 e1''')
A=['tys','ims','xs','tabs','mems','tags','globs','exs','sts','els','dcs']
for j in range(len(A)):
    o.append('  split at eA')
    o.append('  rotate_left; · cases eA')
    o.append('  rename_i %s s%d q%d'%(A[j],j+3,j+1))
o.append('  simp only [Option.some.injEq, Prod.mk.injEq] at eA')
o.append('  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := eA')
o.append('  have a0 := hb')
o.append('  obtain ⟨bm, hb1, hBm⟩ := snd_Bmagic e0 a0')
o.append('  have a1 := AllB_of_eq hb1 a0')
o.append('  obtain ⟨bv, hb2, hBv⟩ := snd_Bversion e1 a1')
o.append('  have a2 := AllB_of_eq hb2 a1')
qs=['q%d'%(j+1) for j in range(11)]+['eC','eD']
for j,(N,v,lam) in enumerate(SEC):
    s='s%d'%(j+2)
    o.append('  obtain ⟨ws%d, us%d, c%d, k%d⟩ := snd_skipc %s a%d'%(j,j,j,j,s,j+2))
    o.append('  have z%d := AllB_of_eq k%d a%d'%(j,j,j+2))
    o.append('  obtain ⟨w%d, b%d, h%d, B%d⟩ := snd_psec (%s) (fun _ h => nomatch h) (by decide) %s z%d'%(j+1,j+1,j+1,j+1,lam,qs[j],j))
    o.append('  have a%d := AllB_of_eq h%d z%d'%(j+3,j+1,j))
o.append('  obtain ⟨ws13, us13, c13, k13⟩ := snd_skipc s15 a15')
o.append('  rw [hend, List.append_nil] at k13')
o.append('  obtain ⟨dopt, hdopt⟩ := dcnt_opt B11')
o.append('  obtain ⟨ds, hds, hdsc⟩ := chkData_sound hcond.2.2')
args=' '.join(val[b] for b in binders)
o.append('  refine @Bmodule.prod0 %s %s'%(args,' '.join(['?_']*108)))
# 가정별 증명
src_h=prod
import importlib
sys.path.insert(0,'gen')
import decgen as D
rest_t=prod
while True:
    mm=re.search(r'∀ ((\{[^{}]*\} ?)+), ', rest_t)
    if not mm: break
    rest_t=rest_t[mm.end():]
parts=[D.strip_parens(p.strip()) for p in D.split_top(rest_t,' → ')][:108]
secname={1:'Btypesec',2:'Bimportsec',3:'Bfuncsec',4:'Btablesec',5:'Bmemsec',13:'Btagsec',6:'Bglobalsec',7:'Bexportsec',9:'Belemsec',10:'Bcodesec',11:'Bdatasec'}
pf={}
pf[1]='exact hok'
wfsec={2:1,3:2,4:6,5:7,6:5,7:4,9:13,10:10,12:8,13:3}
pf[8]='intro v hv\nobtain ⟨x, hx, c, hc, rfl⟩ := mem_zipWith\' hv\nexact func.wf.FUNC (w3 x hx) (w12 c hc).1 (w12 c hc).2'
for hh,sj in wfsec.items(): pf[hh]='exact w%d'%sj
pf[11]='intro v hv; exact w9 v (opt_mem (eS ▸ rfl : «$opt_» start sts = some (some v)) |> fun _ => opt_mem (by rw [eS, hv]))'
pf[14]='intro v hv; simp only [List.mem_map] at hv; obtain ⟨c, hc, rfl⟩ := hv; exact (w12 c hc).2'
pf[15]='intro v hv; simp only [List.mem_map] at hv; obtain ⟨c, hc, rfl⟩ := hv; exact (w12 c hc).1'
eqs=' '.join('k%d, h%d,'%(j,j+1) for j in range(13))
pf[16]='rw [hb1, hb2, %s k13]; simp only [List.append_assoc]'%eqs
pf[17]='exact hBm'; pf[18]='exact hBv'
for gg in range(14):
    base=19+6*gg+(1 if gg>=11 else 0)+(1 if gg>=12 else 0)
    pf[base]='rfl'; pf[base+1]='rfl'; pf[base+2]='exact c%d.1'%gg; pf[base+3]='exact c%d.2'%gg
for j,(N,v,lam) in enumerate(SEC):
    base=23+6*j+(1 if j>=11 else 0)+(1 if j>=12 else 0)
    pf[base]='rfl'
    if N==8: pf[base+1]='exact Bstartsec.prod0 (by rw [eS]; rfl) w9 B9'
    elif N==12:
        pf[base+1]='cases dopt with | none => rfl | some x => (have hx := w11 x (opt_mem hdopt); cases x with | «%» k => (simp only [Option.map, u32v, optMapM, uok\' hx]; rfl))'
        pf[base+2]='exact Bdatacntsec.prod0 (by rw [hdopt]; rfl) w11 B11'
    elif N==10:
        pf[base+1]='rw [zip_codes]; rfl'
        pf[base+2]='exact Bcodesec.prod0 w12 B12'
    else:
        pf[base+1]='exact %s.prod0 w%d B%d'%(secname[N],j+1,j+1)
pf[103]='intro n\' hn; cases dopt with | none => simp at hn | some x => (simp only [Option.map_some, Option.some.injEq] at hn; subst hn; have := hcond.2.1 x (opt_mem hdopt); subst this; simp [u32v])'
pf[104]='rw [cdataidx_dummy] at *; skip'
pf[104]='rw [hds]\nrcases hdsc with hd | hd\n· cases dopt with\n  | none => exact absurd (opt_none hdopt) hd\n  | some x => simp\n· subst hd; simp'
pf[105]='simp only [List.length_map, List.length_zipWith]; omega'
pf[106]='simp only [List.length_map]'
pf[107]='simp only [List.length_map]; exact hcond.1.symm'
pf[108]='intro i hi e fn l x he hfn hl hx; simp only [List.getElem?_map, List.getElem?_zipWith, Option.map_eq_some_iff] at he hl hfn; obtain ⟨c1, hc1, rfl⟩ := he; obtain ⟨c2, hc2, rfl⟩ := hl; rw [hc1] at hc2; cases hc2; rw [hx, hc1] at hfn; simp at hfn; subst hfn; simp'
pf[11]='intro v hv; subst hv; exact w9 v (opt_mem eS)'
for hh in range(1,109):
    t=pf.get(hh,'sorry')
    o.append('  · -- %d: %s'%(hh,parts[hh-1][:70].replace('\n',' ')))
    o.append('\n'.join('    '+x for x in t.split('\n')))
o.append('''
/-- 디코드 결과는 바이트가 나타내는 유일한 모듈이다. -/
theorem decode_spec {b : List Nat} {m : module} (h : decodeModule b = some m) (hb : AllB b) :
    Bmodule b m ∧ ∀ m', Bmodule b m' → m' = m :=
  ⟨snd_decodeModule h hb, fun _ h' => decode_unique h h'⟩
''')
o.append('end Jeongbon.Decode')
print('\n'.join(o))
