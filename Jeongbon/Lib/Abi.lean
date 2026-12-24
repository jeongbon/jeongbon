import Jeongbon.Assemble.CompCall
import Jeongbon.Lib.Txt

/-!
# 성분 값의 규칙 (무신뢰, design.md 8.12의 3)

`VWP`의 규칙: 문자열을 코어 메모리로 내리고(`lower_str`) 메모리에서 들어올린다(`lift_strs`). 의무에는 코어 계약과 `txt`만 나온다.
-/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

/-! ## UTF-8 -/

theorem char_lt (c : Char) : c.toNat < 0x110000 ∧ ¬ (0xD800 ≤ c.toNat ∧ c.toNat ≤ 0xDFFF) := by
  have h := c.valid
  have e : c.val.toNat = c.toNat := rfl
  simp only [UInt32.isValidChar, Nat.isValidChar, e] at h
  omega

theorem mkChar_toNat (c : Char) : mkChar c.toNat = some c := by
  unfold mkChar; rw [if_pos (char_lt c)]; simp

theorem utf8Decode_char (c : Char) (r : List Nat) : utf8Decode (utf8EncodeChar c ++ r) = (utf8Decode r).map (c :: ·) := by
  have h := char_lt c
  have hk := mkChar_toNat c
  unfold utf8EncodeChar
  generalize c.toNat = n at h hk
  dsimp only
  (repeat' split) <;> simp only [List.cons_append, List.nil_append]
  · rw [utf8Decode.eq_def]; dsimp only; rw [if_pos (by omega), hk]; rfl
  · rw [utf8Decode.eq_def]; dsimp only
    rw [if_neg (by omega), if_pos (by omega), if_pos (by simp; omega), show (0xC0 + n / 64 - 0xC0) * 64 + (0x80 + n % 64 - 0x80) = n by omega, hk]; rfl
  · rw [utf8Decode.eq_def]; dsimp only
    rw [show (0xE0 + n / 4096 - 0xE0) * 4096 + (0x80 + n / 64 % 64 - 0x80) * 64 + (0x80 + n % 64 - 0x80) = n by omega]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by simp; omega), hk]; rfl
  · rw [utf8Decode.eq_def]; dsimp only
    rw [show (0xF0 + n / 262144 - 0xF0) * 262144 + (0x80 + n / 4096 % 64 - 0x80) * 4096 + (0x80 + n / 64 % 64 - 0x80) * 64 + (0x80 + n % 64 - 0x80) = n by omega]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by simp; omega), hk]; rfl

theorem utf8Decode_encode (s : String) : utf8Decode (utf8Encode s) = some s.toList := by
  unfold utf8Encode
  induction s.toList with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons, utf8Decode_char, ih]; rfl

theorem utf8Encode_append (a b : String) : utf8Encode (a ++ b) = utf8Encode a ++ utf8Encode b := by
  simp [utf8Encode]

theorem utf8Encode_lt (s : String) : ∀ b ∈ utf8Encode s, b < 256 := by
  intro b hb
  simp only [utf8Encode, List.mem_flatMap] at hb
  obtain ⟨c, -, hb⟩ := hb
  have h := char_lt c
  unfold utf8EncodeChar at hb
  simp only at hb
  (repeat' split at hb) <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;> omega

/-! ## 접근 -/

section
variable {K : Contracts} {cn : Canon} {T : Prop} {α : Type} {Q : α → store → Prop} {s : store} {m : moduleinst}

theorem mem0_bytes {mi : meminst} (hm : m.MEMS[0]? = some 0) (h : s.MEMS[0]? = some mi) : smbytes s m x0 = mi.BYTES := by
  unfold smbytes; rw [show m.MEMS[uval x0]? = some 0 from hm]; simp only [h]

theorem vwp_ret {a : α} (h : Q a s) : VWP K cn T (.ret a) Q s := h

theorem vwp_rbind {β : Type} {b : β} {f : β → Prog α} (h : VWP K cn T (f b) Q s) : VWP K cn T ((Prog.ret b).bind f) Q s := h

theorem vwp_size {k : Nat → Prog α} (hm : m.MEMS[0]? = some 0) (h : VWP K cn T (k (mlen s m)) Q s) : VWP K cn T (.size 0 k) Q s := by
  rintro n ⟨-, mi, h1, -, h2⟩
  rw [mem0_bytes hm h1, h2] at h; exact h

theorem txt_bytes {p n : Nat} (h : p + n ≤ mlen s m) : txt s m p n = (((smbytes s m x0).drop p).take n).map byteNat := by
  apply List.ext_getElem?; intro i
  unfold txt sld
  by_cases hi : i < n
  · have h1 : p + i < (smbytes s m x0).length := by omega
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hi, List.getElem?_take_of_lt hi, List.getElem?_drop,
      List.getElem?_eq_getElem h1]
    simp only [Option.map_some]
    rw [List.drop_eq_getElem_cons h1]
    exact congrArg some (Nat.add_zero _)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem vwp_read {k : List Nat → Prog α} {p n : Nat} (hm : m.MEMS[0]? = some 0)
    (h : p + n ≤ mlen s m → VWP K cn T (k (txt s m p n)) Q s) : VWP K cn T (.read 0 p n k) Q s := by
  rintro bs hl ⟨-, mi, h1, -, h2⟩
  rw [← mem0_bytes hm h1, hl] at h2
  unfold listSlice at h2
  split at h2 <;> simp only [Option.some.injEq, reduceCtorEq] at h2
  rename_i hb
  have := h hb
  rw [txt_bytes hb, h2] at this; exact this

theorem vwp_write {k : Prog α} {p : Nat} {bs : List Nat} (hm : m.MEMS[0]? = some 0)
    (h : p + bs.length ≤ mlen s m → VWP K cn T k Q (smemSet s m x0 p (bs.map byte.«%»))) : VWP K cn T (.write 0 p bs k) Q s := by
  rintro s' ⟨mi, h1, h2, h3, h4, rfl⟩
  rw [mem0_bytes hm h1] at h
  rw [List.length_map] at h3
  have := h h3
  unfold smemSet splice at this
  rw [show m.MEMS[uval x0]? = some 0 from hm] at this
  simp only [h1, List.length_map, h3, ite_true] at this
  simpa [setMem] using this

theorem vwp_trapIf {p : Prop} [Decidable p] {Q : Unit → store → Prop} (h : p → T) (h' : ¬ p → Q () s) : VWP K cn T (trapIf p) Q s := by
  unfold trapIf; split
  · exact h ‹_›
  · exact h' ‹_›

theorem fromBytes_map (bs : List byte) : fromBytes (bs.map byteNat) = ldv bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, fromBytes, ldv, ih]; rfl

theorem fromBytes_txt {p : Nat} (h : p + 4 ≤ mlen s m) : fromBytes (txt s m p 4) = sld32 s m x0 p := by
  rw [txt_bytes h, fromBytes_map]; rfl

theorem vwp_loadInt {p : Nat} {Q : Int → store → Prop} (hm : m.MEMS[0]? = some 0) (h : p + 4 ≤ mlen s m → Q (sld32 s m x0 p : Nat) s) :
    VWP K cn T (loadInt 0 p 4) Q s := by
  refine vwp_read hm fun hb => ?_
  have := h hb
  rw [← fromBytes_txt hb] at this; exact this

theorem alignTo_one (p : Nat) : alignTo p 1 = p := by unfold alignTo; omega

/-! ## 문자열 내리기 -/

theorem carries_i32 {x : Nat} {v : val} (h : Carries (.i32, x) v) : x < 2 ^ 32 ∧ v = i32c x := by
  obtain ⟨h1, h2⟩ := h
  unfold valNat at h2
  split at h2 <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at h2
  rename_i a
  cases a
  subst h2; exact ⟨Elab.val_wf_i32_iff.mp h1, rfl⟩

theorem smemSet_nil {p : Nat} : smemSet s m x0 p [] = s := by
  unfold smemSet
  split
  · split
    · rename_i mi h
      have : splice mi.BYTES p [] = mi.BYTES := by unfold splice; split <;> simp
      rw [this]
      rename_i a _ _
      have h2 : s.MEMS.set a mi = s.MEMS := by
        obtain ⟨h3, rfl⟩ := List.getElem?_eq_some_iff.mp h
        exact List.set_getElem_self h3
      show ({ s with MEMS := s.MEMS.set a mi } : store) = s
      rw [h2]
    · rfl
  · rfl

/-- 문자열 하나를 내린다: `realloc`으로 자리를 얻어 UTF-8로 적는다 -/
theorem lower_str {cx : Opts} (h1 : cx.stringEncoding = .utf8) (h2 : cx.mem = 0) (h64 : cn.cx.mem64 = false) {f : String}
    (hr : cn.realloc = some f) (hf : f ∈ K.names) (hm : m.MEMS[0]? = some 0) {str : String} {n : Nat} (hn : n = (utf8Encode str).length)
    {Q : List Nat → store → Prop}
    (h : n < 2 ^ 32 → K.pre f T s [i32c 0, i32c 0, i32c 1, i32c n] ∧ ∀ s' vs', K.post f s [i32c 0, i32c 0, i32c 1, i32c n] s' vs' →
      ∃ p, vs' = [i32c p] ∧ p < 2 ^ 32 ∧ (T ∨ p + n ≤ mlen s' m) ∧
        (p + n ≤ mlen s' m → Q [p, n] (smemSet s' m x0 p ((utf8Encode str).map byte.«%»)))) :
    VWP K cn T (lowerFlat cx .string (.string str .UTF8 n)) Q s := by
  cases cx; simp only at h1 h2; subst h1 h2
  rw [lowerFlat]
  refine vwp_bind (f := fun _ => _) ?_
  unfold storeStringIntoRange storeStringCopy allocate reallocate
  refine ⟨f, hr, hf, ?_⟩
  simp only [h64, Bool.false_eq_true, if_false, Nat.one_mul]
  intro vs ⟨hl, hv⟩
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, vs = [a, b, c, d] := by
    match vs, hl with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨-, rfl⟩ := carries_i32 hv.1
  obtain ⟨-, rfl⟩ := carries_i32 hv.2.1
  obtain ⟨-, rfl⟩ := carries_i32 hv.2.2.1
  obtain ⟨hn', rfl⟩ := carries_i32 hv.2.2.2
  obtain ⟨h3, h4⟩ := h hn'
  refine ⟨h3, fun s' vs' hp => ?_⟩
  obtain ⟨p, rfl, h5, h6, h7⟩ := h4 s' vs' hp
  refine ⟨p, rfl, h5, vwp_bind (vwp_rbind (vwp_bind (vwp_trapIf (fun h => absurd (alignTo_one p).symm h) fun _ => ?_)))⟩
  refine vwp_size hm (vwp_rbind ?_)
  refine vwp_bind (vwp_trapIf (fun h => h6.resolve_right (by omega)) fun hb => ?_)
  refine vwp_ret (vwp_write hm fun hb' => ?_)
  exact h7 (by omega)

/-- 인자 목록을 평탄하게 내린다 (16개까지는 메모리를 거치지 않는다) -/
theorem lower_flat {cx : Opts} {vs : List Val} {ts : List ValType} {Q : List Nat → store → Prop} (hl : (flattenTypes cx ts).length ≤ MAX_FLAT_PARAMS)
    (h : VWP K cn T ((List.zip vs ts).flatMapM fun (v, t) => lowerFlat cx t v) Q s) : VWP K cn T (lowerFlatValues cx MAX_FLAT_PARAMS vs ts) Q s := by
  unfold lowerFlatValues; simp only [Nat.not_lt.mpr hl, if_false]; exact h

theorem lower_cons {β : Type} {f : β → Prog (List Nat)} {x : β} {xs : List β} {Q : List Nat → store → Prop}
    (h : VWP K cn T (f x) (fun a s => VWP K cn T (xs.flatMapM f) (fun b => Q (a ++ b)) s) s) : VWP K cn T ((x :: xs).flatMapM f) Q s := by
  rw [List.flatMapM_cons]
  exact vwp_bind (vwp_mono (fun a s h => vwp_bind h) h)

theorem lower_nil {β : Type} {f : β → Prog (List Nat)} {Q : List Nat → store → Prop} (h : Q [] s) : VWP K cn T (([] : List β).flatMapM f) Q s := h

/-! ## 문자열 들어올리기 -/

theorem lift_range {cx : Opts} (h1 : cx.stringEncoding = .utf8) (h2 : cx.mem = 0) (hm : m.MEMS[0]? = some 0) {p n : Nat} {str : String} {Q : Val → store → Prop}
    (hT : T ∨ (n ≤ MAX_STRING_BYTE_LENGTH ∧ p + n ≤ mlen s m)) (hs : p + n ≤ mlen s m → txt s m p n = utf8Encode str)
    (h : Q (.string str .UTF8 n) s) : VWP K cn T (loadStringFromRange cx p n) Q s := by
  cases cx; simp only at h1 h2; subst h1 h2
  unfold loadStringFromRange
  refine vwp_bind (vwp_trapIf (fun h => hT.resolve_right (by omega)) fun _ => ?_)
  refine vwp_bind (vwp_trapIf (fun h => absurd (alignTo_one p).symm h) fun _ => ?_)
  refine vwp_size hm (vwp_rbind ?_)
  refine vwp_bind (vwp_trapIf (fun h => hT.resolve_right (by omega)) fun _ => ?_)
  refine vwp_read hm fun hb => vwp_rbind ?_
  rw [hs hb, utf8Decode_encode]
  show Q (.string (String.ofList str.toList) .UTF8 n) s
  rw [String.ofList_toList]; exact h

/-- 결과가 문자열 하나인 함수: 코어 결과 `r`이 가리키는 `(포인터, 길이)`를 읽어 들어올린다 -/
theorem lift_str {cx : Opts} (h1 : cx.stringEncoding = .utf8) (h2 : cx.mem = 0) (h3 : cx.mem64 = false) (hm : m.MEMS[0]? = some 0)
    {r : Nat} {str : String} {Q : List Val × Iter → store → Prop}
    (hT : T ∨ (r % 4 = 0 ∧ r + 8 ≤ mlen s m ∧ sld32 s m x0 (r + 4) ≤ MAX_STRING_BYTE_LENGTH ∧ sld32 s m x0 r + sld32 s m x0 (r + 4) ≤ mlen s m))
    (hs : r + 8 ≤ mlen s m → sld32 s m x0 r + sld32 s m x0 (r + 4) ≤ mlen s m → txt s m (sld32 s m x0 r) (sld32 s m x0 (r + 4)) = utf8Encode str)
    (h : r + 8 ≤ mlen s m → Q ([.string str .UTF8 (sld32 s m x0 (r + 4))], []) s) :
    VWP K cn T (liftFlatValues cx MAX_FLAT_RESULTS [.string] [(.i32, r)]) Q s := by
  obtain ⟨_, _, a1, a2, a3, a4, a5, a6, _⟩ := cx; simp only at h1 h2 h3; subst h1 h2 h3
  have e1 : (flattenTypes (Opts.mk .utf8 false a1 a2 a3 a4 a5 a6 0) [.string]).length > MAX_FLAT_RESULTS := by
    simp [flattenTypes, flattenType, MAX_FLAT_RESULTS]
  have e2 : alignment (Opts.mk .utf8 false a1 a2 a3 a4 a5 a6 0) (.tuple [.string]) = 4 := by simp [alignment, alignmentTuple, Opts.ptrSize]
  have e3 : elemSize (Opts.mk .utf8 false a1 a2 a3 a4 a5 a6 0) (.tuple [.string]) = 8 := by
    simp [elemSize, elemSizeTuple, alignment, alignmentTuple, alignTo, Opts.ptrSize]
  have e4 : alignment (Opts.mk .utf8 false a1 a2 a3 a4 a5 a6 0) .string = 4 := by simp [alignment, Opts.ptrSize]
  unfold liftFlatValues
  dsimp only
  rw [if_pos e1, e2, e3]
  change VWP K cn T (Prog.bind (Prog.bind (trapIf (r ≠ alignTo r 4)) _) _) Q s
  refine vwp_bind (vwp_bind (vwp_trapIf (fun h => hT.resolve_right fun hh => h (by unfold alignTo; omega)) fun hr => ?_))
  refine vwp_size hm (vwp_rbind ?_)
  refine vwp_bind (vwp_trapIf (fun h => hT.resolve_right fun hh => by have : r + 8 > mlen s m := h; omega) fun hb => ?_)
  have hb : r + 8 ≤ mlen s m := Nat.not_lt.mp hb
  have hr : alignTo r 4 = r := (Classical.not_not.mp hr).symm
  rw [loadTuple]
  have e5 : coerce .i32 (Opts.mk .utf8 false a1 a2 a3 a4 a5 a6 0).ptrType r = r := rfl
  rw [e5, e4, hr, load, loadString]
  refine vwp_bind (vwp_bind (vwp_bind (vwp_loadInt hm fun _ => vwp_bind (vwp_loadInt hm fun _ => ?_))))
  refine lift_range rfl rfl hm (hT.imp_right fun hh => hh.2.2) (hs hb) ?_
  rw [loadTuple]
  exact h hb
end

/-! ## 새 자리에 적은 글 -/

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem txt_put {S : store} {m : moduleinst} {p : Nat} {bs : List Nat} (h : p + bs.length ≤ mlen S m) :
    txt (smemSet S m x0 p (bs.map byte.«%»)) m p bs.length = bs := by
  have h' : p + (bs.map byte.«%»).length ≤ (smbytes S m x0).length := by simpa using h
  rw [txt_bytes (by rw [smbytes_set, splice_length]; exact h), smbytes_set, splice_in h', List.append_assoc]
  rw [List.drop_append_of_le_length (by simp; omega), List.drop_take, Nat.sub_self, List.take_zero, List.nil_append,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), List.map_map]
  exact List.map_id'' (fun _ => rfl) _

/-- 막 얻은 자리(비었으면 없다)에 글을 적은 뒤 -/
theorem World.put {H : HL} {fs : List funcinst} {S : store} {m : moduleinst} {L : List (Nat × Nat)} {g : Option val} {p n : Nat} {bs : List Nat} (hb : bs.length = n)
    (h : (n = 0 ∧ World H fs m S L g) ∨ (n ≠ 0 ∧ World H fs m S ((p, cls n) :: L) g ∧ n ≤ 2 ^ cls n)) (hl : p + n ≤ mlen S m) :
    ∃ L1, ((n = 0 ∧ L1 = L) ∨ (n ≠ 0 ∧ L1 = (p, cls n) :: L)) ∧ World H fs m (smemSet S m x0 p (bs.map byte.«%»)) L1 g ∧
      txt (smemSet S m x0 p (bs.map byte.«%»)) m p n = bs ∧ Eff m S (smemSet S m x0 p (bs.map byte.«%»)) (Kept H L) := by
  subst hb
  rcases h with ⟨h0, hw⟩ | ⟨h0, hw, hc⟩
  · obtain rfl := List.eq_nil_of_length_eq_zero h0
    rw [List.map_nil, smemSet_nil]
    exact ⟨L, .inl ⟨rfl, rfl⟩, hw, rfl, .refl hw.mem⟩
  · refine ⟨_, .inr ⟨h0, rfl⟩, hw.setBlk (.here (Nat.le_refl _) (by simpa using hc)), txt_put hl, ?_⟩
    refine (Eff.set hw.mem p _ (by simpa using hl)).mono fun a ha => ?_
    have := ha.sep hw
    rw [List.length_map]; omega

/-- 나른 값의 목록 -/
theorem carries_nil {vs : List val} (h : CarriesAll [] vs) : vs = [] := List.eq_nil_of_length_eq_zero h.1.symm
theorem carries_cons {x : Nat} {xs : List (CoreValType × Nat)} {vs : List val} (h : CarriesAll ((.i32, x) :: xs) vs) :
    ∃ ws, x < 2 ^ 32 ∧ vs = i32c x :: ws ∧ CarriesAll xs ws := by
  obtain ⟨h1, h2⟩ := h
  cases vs with
  | nil => cases h1
  | cons v ws =>
    obtain ⟨h3, rfl⟩ := carries_i32 (h2 ((.i32, x), v) (by simp))
    exact ⟨ws, h3, rfl, by simpa using h1, fun p hp => h2 p (by simp [hp])⟩
end

end Jeongbon.Lib
