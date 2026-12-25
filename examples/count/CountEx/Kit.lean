import CountEx.Spec
import Jeongbon.Tool.Co
import Jeongbon.Assemble.ReactNK

/-! # count의 불변식 -/

namespace CountEx
open Jeongbon Jeongbon.Assemble.React.Multi Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Abi

abbrev Kt (_ : List funcinst) (_ : moduleinst) : Contracts := .of []

/-- `count(n)`의 스트림으로 `vs`가 건너가도 된다 / `vs`로 닫아도 된다 -/
def al (n : Nat) (vs : List Val) : Prop := ∃ k ≤ n, vs = upto k
def cl (n : Nat) (vs : List Val) : Prop := vs = upto n

def str (x : Hst Nat) : Str := { n := x.p, took := x.took, want := x.want, seen := x.seen }
def sts (calls : Nat → Option Nat) (f : Hs Nat) : prog.W := ({ calls := calls, strs := fun h => (f h).map str } : St)

theorem set_str (f : Hs Nat) (h : Nat) (l : Option (Hst Nat)) : set (fun h => (f h).map str) h (l.map str) = fun j => ((upd f h l) j).map str := by
  funext j; simp only [set, upd]; split <;> rfl

/-- 채널의 장부는 바깥이 그 스트림에서 읽은 것이다 -/
theorem sol (calls : Nat → Option Nat) : SoL prog al cl (sts calls) id where
  read f h p d n hf := by
    show (match (f h).map str with | some x => ({ calls := calls, strs := set (fun h => (f h).map str) h (some { x with want := some n }) } : St) | none => _) = _
    rw [hf]; exact congrArg (St.mk calls) (set_str f h (some ⟨p, d, some n, false⟩))
  copied f h p d n c q vs _ hf h1 h2 h3 h4 := by
    refine ⟨⟨str ⟨p, d, n, false⟩, by show (f h).map str = _; rw [hf]; rfl, h1, h2, h3, h4⟩, ?_⟩
    show (match (f h).map str with | some x => ({ calls := calls, strs := set (fun h => (f h).map str) h (some { x with took := x.took ++ vs, want := none, seen := decide (q % 16 = 1) }) } : St) | none => _) = _
    rw [hf]; exact congrArg (St.mk calls) (set_str f h (some ⟨p, d ++ vs, none, decide (q % 16 = 1)⟩))
  cancel _ _ _ _ _ _ := rfl
  drop f h p d b _ := congrArg (St.mk calls) (set_str f h none)

/-- 값 `i`, …, `i + k - 1` -/
def seg (i k : Nat) : List Val := (List.range k).map fun j => .int (i + j : Nat)
theorem seg_len {i k : Nat} : (seg i k).length = k := by simp [seg]
theorem upto_seg {i k q : Nat} (h : q ≤ k) : upto i ++ (seg i k).take q = upto (i + q) := by
  unfold upto seg
  rw [← List.map_take, List.take_range, Nat.min_eq_left h, List.range_add, List.map_append, List.map_map]
  rfl

def Mem (m : moduleinst) (s : store) : Prop := MemOk s m x0 ∧ 1114112 ≤ mlen s m ∧ mlen s m ≤ capB
/-- 버퍼에 `i`부터 `k`개가 놓여 있다 -/
def Got (m : moduleinst) (i k : Nat) (s : store) : Prop := Mem m s ∧ Words m 1048576 (seg i k) s
def buf (k : Nat) : Buf := ⟨writes, { writes.cx with direction := .lift }, 1048576, k⟩

def cs (t : Nat) : CS := { task := t, ex := count }
def csr (t : Nat) : CS := (cs t).returned

abbrev Gh := Multi.Gh (Hst Nat) Nat Unit Unit

/-- 호출의 기록은 인자 `n`이고, 성분의 손을 떠난 채널은 쓰는 끝을 닫은 스트림뿐이다 -/
def cf (I : Impl) (F tys names) (m : moduleinst) : Cf (Env0.mk I prog F tys names m) (Hst Nat) Nat Unit Unit where
  sts _ calls f := sts calls f
  Os c := ∃ g h, c = sOutD id al cl g h
  Own l := l ≠ none
  Ag _ _ _ := False
  M _ _ s := Mem m s
  En nm args cl n := nm = "count" ∧ args = [.int (n : Nat)] ∧ n < 2 ^ 32 ∧ cl = []

theorem lds (I : Impl) {K : Contracts} {m : moduleinst} (h0 : m.MEMS[0]? = some 0) {i k : Nat} : Lds K .u32 (buf k) (seg i k) (Got m i k) := by
  useI I, noHost
  exact lds_words h0 rfl seg_len.symm fun s h => h.2

theorem al_seg {n i k : Nat} (h : i + k ≤ n) : ∀ q ≤ (seg i k).length, al n (upto i ++ (seg i k).take q) := by
  intro q hq; rw [seg_len] at hq
  exact ⟨i + q, by omega, upto_seg hq⟩

section
variable {I : Impl} {F tys} {names : Nat → Option String} {m : moduleinst} {K : Contracts}

theorem only {nm : String} {e : Export} (h : prog.iface.exports nm = some e) : nm = "count" ∧ e = count := by
  have h : (if nm = "count" then some count else none) = some e := h
  split at h <;> cases h
  exact ⟨‹_›, rfl⟩

theorem cfok : CfOk K (cf I F tys names m) where
  nw _ _ _ := ⟨fun _ _ h => h, fun _ _ _ _ h => h.elim⟩
  os _ calls _ := by rintro _ ⟨g, h, rfl⟩; exact ⟨fun _ _ _ _ h => h.1, fun N => sOutD_ok (fun _ _ => trivial) (sol calls) N⟩
  trap h := by cases h
  cxl _ _ _ _ h := h
  exps nm e h := by obtain ⟨-, rfl⟩ := only h; exact ⟨rfl, rfl, ⟨_, rfl⟩, by decide, by intro t ht; obtain rfl := List.mem_singleton.mp ht; exact .inl rfl⟩
  argA := by rintro _ l x y t ⟨g, h, rfl⟩ ⟨-, h1, -⟩ - - - h2; rw [h1] at h2; cases h2
  argB := by rintro _ l x y ⟨g, h, rfl⟩ ⟨-, -, h2⟩ h3 -; rcases h2 with h2 | ⟨l0, rfl, -⟩; · rw [h2] at h3; cases h3
             · exact fun h => by cases h
  call nm e h _ calls f t args _ hg := by
    obtain ⟨rfl, rfl⟩ := only h
    refine ⟨fun o ho hc => ?_, fun cl hA hc => ?_⟩
    rotate_left
    · obtain rfl : cl = [] := hc
      cases hA with
      | one _ hf hA => cases hA; obtain ⟨n, rfl, hn⟩ := fits_u32 hf; exact ⟨n, rfl, rfl, rfl, hn, rfl⟩
    · obtain ⟨hs, hg⟩ := hg
      rw [given_none (Env0.mk I prog F tys names m) hg (by decide)] at ho; cases ho
  fit _ _ h := h.elim

theorem gds0 {mm : Mp} {pr : List Nat} : Gds K (cf I F tys names m) () mm pr [] := ⟨(fun _ h => by cases h), fun _ h => h.elim⟩

theorem gds1 {mm : Mp} {pr : List Nat} {c : Chan (Hst Nat)} (h : ∀ rs, Good K (cf I F tys names m) () mm rs c) : Gds K (cf I F tys names m) () mm pr [c] :=
  ⟨fun c' hc => by obtain rfl := List.mem_singleton.mp hc; exact h _, fun _ h => h.elim⟩

/-- 이 컴포넌트가 쥐는 채널: `count(n)`이 돌려준 스트림 -/
abbrev Ch (j n : Nat) (mi : Option Nat) (sent : List Val) (g h : Nat) : Chan (Hst Nat) := sOut id al .u32 { ix := some j } n mi none sent g h

theorem ch_ok {mm : Mp} {rs : Rs (Hst Nat) Nat} {j n mi sent g h} : Good K (cf I F tys names m) () mm rs (Ch j n mi sent g h) :=
  good_sOut (al := al) (fi := cl) (fun _ _ => trivial) (fun calls => sol calls) (fun _ h => by cases h) (by rintro _ _ ⟨⟩) (by rintro _ _ ⟨⟩)
end

/-- `stream.new`의 답: 아래 32비트가 읽는 끝, 위 32비트가 쓰는 끝 -/
theorem ends_eq {i j : Nat} (hi : i < 2 ^ 28) (hj : j < 2 ^ 28) : ∃ e, i ||| j <<< 32 = e ∧ e < 2 ^ 64 ∧ e % 2 ^ 32 = i ∧ e / 2 ^ 32 = j := by
  refine ⟨_, rfl, ?_⟩
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (i := 32) (by omega)]
  omega

theorem carr64 {x : Nat} {vs : List val} (h : CarriesAll [(.i64, x)] vs) : vs = [.CONST .I64 (.«%» x)] := by
  obtain ⟨h1, h2⟩ := h
  match vs, h1 with
  | [v], _ => exact congrArg (fun v => [v]) (carries_i64 (h2 ((.i64, x), v) (by simp)))

end CountEx
