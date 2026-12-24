import Jeongbon.Decode.Module
import Jeongbon.Decode.SndG4

/-! # 모듈 디코드의 건전성: 섹션·사용자 정의 섹션·표·코드 항목 (손으로 씀, 무신뢰)

`decodeModule b = some m`이면 `Bmodule b m`이다. 앞의 완전성·유일성(`Module.lean`)과 합치면, 디코드 결과는
바이트의 유일한 모듈이다. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Jeongbon.Decode
open Jeongbon.Wasm

theorem AllB_take {s : List Nat} (h : AllB s) (n : Nat) : AllB (s.take n) := fun x hx => h x (List.mem_of_mem_take hx)
theorem AllB_drop {s : List Nat} (h : AllB s) (n : Nat) : AllB (s.drop n) := fun x hx => h x (List.mem_of_mem_drop hx)

theorem Bbyte_one {k : Nat} (hk : k < 256) : Bbyte [k] (.«%» k) :=
  Bbyte.prod0 (byte_ok hk) rfl (Nat.zero_le _) (by omega) rfl

/-- 섹션 하나 -/
theorem snd_psec {en : Type} {BX : List Nat → List en → Prop} {W : List en → Prop} {p : Nat → P (List en)}
    {f N' : Nat} (hp : ∀ {s v r}, p f s = some (v, r) → AllB s → W v ∧ ∃ b, s = b ++ r ∧ BX b v)
    (hW : W []) (hN : N' < 256) {s : List Nat} {v : List en} {r : List Nat}
    (h : psec N' p f s = some (v, r)) (hs : AllB s) :
    W v ∧ ∃ b, s = b ++ r ∧ Bsection_ en BX N' b v := by
  unfold psec at h
  split at h
  · rename_i k t
    split at h
    · rename_i hk
      subst hk
      split at h
      · rename_i len t' hu
        split at h
        · rename_i hl
          split at h
          · rename_i v' hpv
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hs' : AllB t := hs.tail
            have hw := u32_wf hu hs'
            obtain ⟨bu, rfl, hbu⟩ := snd_u32 hu hs'
            obtain ⟨hW', b', hb', hB⟩ := hp hpv (AllB_take hs'.right len)
            simp only [List.append_nil] at hb'
            subst hb'
            refine ⟨hW', [k] ++ bu ++ t'.take len, ?_, ?_⟩
            · simp
            · exact Bsection_.prod0 (len := len) rfl rfl (byte_ok hN) (Bbyte_one hN) rfl
                (by rw [uok' hw]; rfl) hbu rfl hB (by simp; omega)
          · cases h
        · cases h
      · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hW, [], rfl, Bsection_.prod1 rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hW, [], rfl, Bsection_.prod1 rfl⟩

/-! ## 사용자 정의 섹션 -/

def CustOK (ws : List (List Nat)) (us : List Unit) : Prop :=
  us.length = ws.length ∧ ∀ i, i < ws.length → ∀ w u, ws[i]? = some w → us[i]? = some u → Bcustomsec w u

theorem Bcustom_of {bn : List Nat} {nm : name} (hn : Bname bn nm) (rest : List Nat) (hr : AllB rest) :
    Bcustom (bn ++ rest) [] := by
  refine Bcustom.prod0 (v7 := rest.map (fun x => [x])) (v9 := rest.map (fun x => byte.«%» x)) rfl rfl hn rfl ?_ ?_ ?_
  · clear hr; induction rest with
    | nil => rfl
    | cons a rest ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append]; rw [← ih]
  · simp
  · intro i hi w u hw hu
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hw hu
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨y, hy, rfl⟩ := hu
    rw [hx] at hy; cases hy
    exact Bbyte_one (hr x (List.mem_of_getElem? hx))

theorem snd_custom {t : List Nat} {len : Nat} {t' : List Nat} (hu : pu32 (t.length + 1) t = some (.«%» len, t'))
    (hl : len ≤ t'.length) (hn : (pname (t.length + 1) (t'.take len)).isSome = true) (hs : AllB (0 :: t)) :
    ∃ c, t = c ++ t'.drop len ∧ Bcustomsec (0 :: c) () := by
  have hs' : AllB t := hs.tail
  have hw := u32_wf hu hs'
  obtain ⟨bu, rfl, hbu⟩ := snd_u32 hu hs'
  obtain ⟨⟨nm, rest⟩, hp⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨_, bn, hbn, hB⟩ := snd_Bname hp (AllB_take hs'.right len)
  refine ⟨bu ++ t'.take len, by simp, ?_⟩
  refine Bcustomsec.prod0 (v2 := []) ?_
  refine Bsection_.prod0 (len := len) (v1 := 0 :: (bu ++ t'.take len)) rfl rfl (byte_ok (by decide)) (Bbyte_one (by decide)) rfl
    (by rw [uok' hw]; rfl) hbu rfl ?_ (by simp; omega)
  rw [hbn]
  exact Bcustom_of hB rest (fun x hx => AllB_take hs'.right len x (by rw [hbn]; exact List.mem_append_right _ hx))

/-- 건너뛴 바이트는 사용자 정의 섹션들이다. -/
theorem snd_skipc : ∀ s, AllB s → ∃ ws us, CustOK ws us ∧ s = ws.flatten ++ skipc s := by
  intro s
  induction s using skipc.induct with
  | case1 t len t' h hc ih =>
    intro hs
    obtain ⟨c, hc', hC⟩ := snd_custom h hc.1 hc.2 hs
    have e : skipc (0 :: t) = skipc (t'.drop len) := by
      rw [skipc.eq_def]; simp only []; split
      · rename_i h'; rw [h] at h'; cases h'; rw [if_pos hc]
      · rename_i h'; rw [h] at h'; (try cases h')
    have hs2 : AllB (t'.drop len) := by rw [hc'] at hs; exact hs.tail.right
    obtain ⟨ws, us, ⟨hl, hall⟩, hr⟩ := ih hs2
    refine ⟨(0 :: c) :: ws, () :: us, ⟨by simp [hl], ?_⟩, ?_⟩
    · intro i hi w u hw hu
      cases i with
      | zero => simp at hw hu; subst hw; exact hC
      | succ i => simp at hw hu hi; exact hall i (by omega) w u hw hu
    · rw [e, List.flatten_cons, hc'] ; conv => lhs; rw [hr]
      simp
  | case2 t len t' h hc =>
    intro _
    refine ⟨[], [], ⟨rfl, by simp⟩, ?_⟩
    have e : skipc (0 :: t) = 0 :: t := by
      rw [skipc.eq_def]; simp only []; split
      · rename_i h'; rw [h] at h'; cases h'; rw [if_neg hc]
      · rename_i h'; rw [h] at h'; (try cases h')
    rw [e]; rfl
  | case3 t h =>
    intro _
    refine ⟨[], [], ⟨rfl, by simp⟩, ?_⟩
    have e : skipc (0 :: t) = 0 :: t := by
      rw [skipc.eq_def]; simp only []; split
      · rename_i h'; rw [h] at h'; (try cases h')
      · rfl
    rw [e]; rfl
  | case4 s h =>
    intro _
    refine ⟨[], [], ⟨rfl, by simp⟩, ?_⟩
    rw [skipc_nz (fun t e => h t e)]; rfl

/-! ## 표와 코드 항목 -/

theorem snd_Btable {f : Nat} {s : List Nat} {v : table} {r : List Nat} (h : ptable f s = some (v, r)) (hs : AllB s) :
    table.wf v ∧ ∃ b, s = b ++ r ∧ Btable b v := by
  unfold ptable at h
  split at h
  · rename_i k t
    split at h
    · rename_i hk
      subst hk
      split at h
      · rename_i t
        split at h
        · rename_i tt t2 ht
          split at h
          · rename_i e t3 he
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨wt, bt, rfl, hbt⟩ := snd_Btabletype ht hs.tail.tail
            obtain ⟨we, be, rfl, hbe⟩ := snd_Bexpr he (hs.tail.tail.right)
            exact ⟨table.wf.TABLE wt we, [64] ++ [0] ++ bt ++ be, by simp,
              Btable.prod1 wt we rfl rfl rfl rfl rfl rfl hbt rfl hbe⟩
          · cases h
        · cases h
      · cases h
    · split at h
      · rename_i tt t2 ht
        split at h
        rename_i at' lim nul ht'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨wt, bt, he, hbt⟩ := snd_Btabletype ht hs
        cases wt with
        | «%%%» wl wr =>
          cases wr with
          | REF wh =>
            refine ⟨table.wf.TABLE (tabletype.wf.«%%%» wl (reftype.wf.REF wh)) ?_, bt, he, ?_⟩
            · intro i hi
              simp only [List.mem_singleton] at hi
              subst hi
              constructor; exact wh
            · refine Btable.prod0 («at» := at') («o?9» := nul) (tabletype.wf.«%%%» wl (reftype.wf.REF wh)) wh wl hbt ?_ (by simp)
              cases nul with
              | none => rfl
              | some x => cases x; simp
      · cases h
  · cases h

theorem snd_BcodeS {f : Nat} {s : List Nat} {v : code} {r : List Nat} (h : pcodeS f s = some (v, r)) (hs : AllB s) :
    code.wf v ∧ ∃ b, s = b ++ r ∧ Bcode b v := by
  unfold pcodeS at h
  split at h
  · rename_i len t hu
    split at h
    · rename_i hl
      split at h
      · rename_i c hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hw := u32_wf hu hs
        obtain ⟨bu, rfl, hbu⟩ := snd_u32 hu hs
        obtain ⟨wc, bc, hbc, hB⟩ := snd_Bfunc hc (AllB_take hs.right len)
        simp only [List.append_nil] at hbc
        refine ⟨wc, bu ++ t.take len, by simp, ?_⟩
        rw [← hbc] at hB
        exact Bcode.prod0 (len := len) wc rfl rfl (by rw [uok' hw]; rfl) hbu rfl hB (by simp; omega)
      · cases h
    · cases h
  · cases h


end Jeongbon.Decode
