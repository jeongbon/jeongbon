import Jeongbon.Elab.Exn
import Jeongbon.Elab.Gc
import Jeongbon.Rules.GcSeg

/-!
# 구조체와 배열을 엔진에 잇기 (무신뢰)

- 형: 가정에 있는 `ArrTy m x mt zt`, `StTy m x ts`.
- 칸 찾기(`wpe_heap`): `S.ARRAYS[p]? = some ai` 꼴 가정을 찾되, 그 사이의 만들기와 쓰기를 지나간다.
- 값과 칸을 오가는 계산(`wpe_pack`, `wpe_unpack`)은 명세의 함수를 그대로 계산한다.
-/
namespace Jeongbon.Elab
open Jeongbon.Wasm Jeongbon.Rules Jeongbon.Logic

/-- 힙에서 인스턴스 찾기 -/
syntax "wpe_heap" : tactic
macro_rules
  | `(tactic| wpe_heap) => `(tactic| first
      | with_reducible assumption
      | (simp only [sheap_STRUCTS, sheap_ARRAYS, sheap_EXNS]; wpe_heap)
      | (with_reducible apply get_app_old; wpe_heap)
      | (with_reducible refine get_set_ne (by omega) ?_; wpe_heap)
      | wpe_hook)

/-- 칸 하나 찾기 -/
syntax "wpe_field" : tactic
macro_rules
  | `(tactic| wpe_field) => `(tactic| first
      | with_reducible assumption
      | (with_reducible exact rfl)
      | (with_reducible apply get_set_same; wpe_field)
      | (with_reducible refine get_set_ne (by omega) ?_; wpe_field)
      | exact rfl
      | wpe_hook)

macro "wpe_pack" : tactic => `(tactic| first
  | with_reducible exact pack_i32 | with_reducible exact pack_i64 | with_reducible exact pack_f32 | with_reducible exact pack_f64
  | with_reducible exact pack_v128 | with_reducible exact pack_i8 | with_reducible exact pack_i16
  | with_reducible exact pack_null | with_reducible exact pack_struct | with_reducible exact pack_array | with_reducible exact pack_func
  | with_reducible exact pack_ref | with_reducible assumption | exact rfl | wpe_hook)
macro "wpe_unpack" : tactic => `(tactic| first
  | with_reducible exact unpack_i32 | with_reducible exact unpack_i64 | with_reducible exact unpack_f32 | with_reducible exact unpack_f64
  | with_reducible exact unpack_v128
  | (with_reducible refine unpack_i8 ?_; wpe_bound) | (with_reducible refine unpack_i16 ?_; wpe_bound)
  | with_reducible exact unpack_null | with_reducible exact unpack_struct | with_reducible exact unpack_array | with_reducible exact unpack_func
  | with_reducible exact unpack_ref | with_reducible assumption | exact rfl | wpe_hook)
syntax "wpe_packs" : tactic
macro_rules
  | `(tactic| wpe_packs) => `(tactic| first
      | with_reducible exact spacks_nil
      | with_reducible exact mpack_nil
      | (with_reducible apply spacks_cons; (focus wpe_pack); wpe_packs)
      | (with_reducible apply mpack_cons; (focus wpe_pack); wpe_packs))
macro "wpe_dflt" : tactic => `(tactic| first
  | with_reducible exact dflt_i32 | with_reducible exact dflt_i8 | with_reducible exact dflt_i16 | with_reducible exact dflt_i64
  | with_reducible exact dflt_v128 | with_reducible exact dflt_ref | exact rfl)
syntax "wpe_defaults" : tactic
macro_rules
  | `(tactic| wpe_defaults) => `(tactic| first
      | with_reducible exact defs_nil
      | (with_reducible apply defs_cons; (focus wpe_dflt); wpe_defaults))
macro "wpe_hrng" : tactic => `(tactic| (
  (try simp only [List.length_set, List.length_replicate, List.length_cons, List.length_nil, rsplice_length, dflds_length, eflds_length, zbn])
  first | with_reducible assumption | omega | wpe_hook))
macro "wpe_heap_in" : tactic => `(tactic| (intro _ _ _hal _hag _hz; (try simp only [wpe_keep] at _hal _hag _hz ⊢)))
macro "wpe_heap_set" : tactic => `(tactic| (intro _hag _hz; (try simp only [wpe_keep] at _hag _hz ⊢)))
macro "wpe_ty" : tactic => `(tactic| first | with_reducible assumption | wpe_hook)

macro_rules
  | `(tactic| wpe_ext «ARRAY.NEW_FIXED») => `(tactic| focus (
      apply wp_array_new_fixed_e
      case ht => wpe_ty
      case hops => (wpe_flat; (try simp only [List.length_cons, List.length_nil, List.drop, Nat.reduceAdd]); wpe_args)
      case hl => rfl
      case hp => wpe_packs
      case hk32 => decide
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_in))
  | `(tactic| wpe_ext «ARRAY.NEW») => `(tactic| focus (
      apply wp_array_new_e
      case ht => wpe_ty
      case hops => wpe_ops_any
      case hp => wpe_pack
      case hn => wpe_bound
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_in))
  | `(tactic| wpe_ext «ARRAY.NEW_DEFAULT») => `(tactic| focus (
      apply wp_array_new_default_e
      case ht => wpe_ty
      case hd => wpe_dflt
      case hv => wpe_wf
      case hops => wpe_ops
      case hp => wpe_pack
      case hn => wpe_bound
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_in))
  | `(tactic| wpe_ext «ARRAY.LEN») => `(tactic| focus (
      apply wp_array_len_e
      case hops => wpe_ops
      case ha => wpe_heap
      case hl => wpe_hrng))
  | `(tactic| wpe_ext «ARRAY.GET») => `(tactic| focus (
      apply wp_array_get_e
      case ht => wpe_ty
      case hops => wpe_ops
      case ha => wpe_heap
      case hf => wpe_field
      case hu => wpe_unpack
      case' hk => (intro _hvw; (try simp only [extv_u, extv_s]))))
  | `(tactic| wpe_ext «ARRAY.SET») => `(tactic| focus (
      apply wp_array_set_e
      case ht => wpe_ty
      case hops => wpe_ops_any
      case ha => wpe_heap
      case hil => wpe_hrng
      case hp => wpe_pack
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_set))
  | `(tactic| wpe_ext «STRUCT.NEW») => `(tactic| focus (
      apply wp_struct_new_e
      case ht => wpe_ty
      case hk0 => rfl
      case hops => (wpe_flat; (try simp only [List.length_cons, List.length_nil, List.drop, Nat.reduceAdd]); wpe_args)
      case hp => wpe_packs
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_in))
  | `(tactic| wpe_ext «STRUCT.NEW_DEFAULT») => `(tactic| focus (
      apply wp_struct_new_default_e
      case ht => wpe_ty
      case hd => wpe_defaults
      case hvs => wpe_wf
      case hp => wpe_packs
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_in))
  | `(tactic| wpe_ext «STRUCT.GET») => `(tactic| focus (
      apply wp_struct_get_e
      case ht => wpe_ty
      case hti => exact rfl
      case hops => wpe_ops
      case ha => wpe_heap
      case hf => wpe_field
      case hu => wpe_unpack
      case hiw => wpe_wf
      case' hk => (intro _hvw; (try simp only [extv_u, extv_s]))))
  | `(tactic| wpe_ext «STRUCT.SET») => `(tactic| focus (
      apply wp_struct_set_e
      case ht => wpe_ty
      case hti => exact rfl
      case hops => wpe_ops_any
      case ha => wpe_heap
      case hil => wpe_hrng
      case hp => wpe_pack
      case hR => exact fun _ _ => trivial
      case hiw => wpe_wf
      case' hk => wpe_heap_set))

/-- 칸들이 형에 맞음 -/
macro "wpe_fld" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible exact fldOk_i32 | with_reducible exact fldOk_i64 | with_reducible exact fldOk_f32 | with_reducible exact fldOk_f64
  | with_reducible exact fldOk_v128 | with_reducible exact fldOk_ref | (with_reducible apply fldOk_i8; omega) | (with_reducible apply fldOk_i16; omega)
  | exact ⟨_, rfl, rfl⟩ | wpe_hook)
syntax "wpe_flds" : tactic
macro_rules
  | `(tactic| wpe_flds) => `(tactic| first
      | with_reducible assumption
      | with_reducible exact fldsOk_nil
      | with_reducible exact fldsOk_e
      | (with_reducible apply fldsOk_cons; (focus wpe_fld); wpe_flds)
      | (with_reducible apply fldsOk_rep; wpe_fld)
      | (with_reducible apply fldsOk_set; (focus wpe_flds); wpe_fld)
      | (with_reducible apply fldsOk_spl; (focus wpe_flds); wpe_flds)
      | (with_reducible apply fldsOk_sub; wpe_flds)
      | (with_reducible refine fldsOk_d (by assumption) rfl ?_; wpe_hrng)
      | wpe_hook)
macro "wpe_seg" : tactic => `(tactic| first | with_reducible assumption | (simp only [wpe_keep]; with_reducible assumption) | wpe_hook)
macro "wpe_hrng_k" : tactic => `(tactic| ((try simp only [wpe_keep]); wpe_hrng))

macro_rules
  | `(tactic| wpe_ext «ARRAY.FILL») => `(tactic| focus (
      apply wp_array_fill_e
      case ht => wpe_ty
      case hops => wpe_ops_any
      case ha => wpe_heap
      case hil => wpe_hrng
      case h32 => wpe_hrng
      case hp => wpe_pack
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_set))
  | `(tactic| wpe_ext «ARRAY.COPY») => `(tactic| focus (
      apply wp_array_copy_e
      case ht => wpe_ty
      case ht' => wpe_ty
      case hops => wpe_ops
      case ha => wpe_heap
      case hb => wpe_heap
      case h1 => wpe_hrng
      case h2 => wpe_hrng
      case h3 => wpe_hrng
      case h4 => wpe_hrng
      case hf => wpe_flds
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_set))
  | `(tactic| wpe_ext «ARRAY.INIT_DATA») => `(tactic| focus (
      apply wp_array_init_data_e
      case ht => wpe_ty
      case hnz => rfl
      case hops => wpe_ops
      case ha => wpe_heap
      case hd => wpe_seg
      case h1 => wpe_hrng
      case h2 => wpe_hrng_k
      case h3 => wpe_hrng
      case h4 => wpe_hrng
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_set))
  | `(tactic| wpe_ext «ARRAY.INIT_ELEM») => `(tactic| focus (
      apply wp_array_init_elem_e
      case ht => wpe_ty
      case hops => wpe_ops
      case ha => wpe_heap
      case h1 => wpe_hrng
      case h2 => wpe_hrng_k
      case h3 => wpe_hrng
      case h4 => wpe_hrng
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_set))
  | `(tactic| wpe_ext «ARRAY.NEW_DATA») => `(tactic| focus (
      apply wp_array_new_data_e
      case ht => wpe_ty
      case hnz => rfl
      case hops => wpe_ops
      case hd => wpe_seg
      case h2 => wpe_hrng_k
      case hi => wpe_bound
      case hn => wpe_bound
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_in))
  | `(tactic| wpe_ext «ARRAY.NEW_ELEM») => `(tactic| focus (
      apply wp_array_new_elem_e
      case ht => wpe_ty
      case hops => wpe_ops
      case hd => wpe_seg
      case h2 => wpe_hrng_k
      case hi => wpe_bound
      case hn => wpe_bound
      case hR => exact fun _ _ => trivial
      case' hk => wpe_heap_in))

end Jeongbon.Elab
