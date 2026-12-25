import CounterEx.Fn.incr.Body
import CounterEx.Spec
import Jeongbon.Elab.Par

namespace CounterEx.Fn.incr
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {cb : Nat} {m : moduleinst} (ι : Ix) (hm0 : ι.mem 0 = x0) (hmem : m.MEMS[0]? = some 0)
    (L : LockAt (U := Unit) K busy 0 ⟨0, 65536, 4⟩ (rng 0 65540 65544) (fun (a : Nat) S => sld32 S m x0 65540 = a))
    {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (.CONST .I32 (uN.«%» 0))], m⟩))
    (hsh : Shr S 0) (hlen : (smbytes S m x0).length = 131072) :
    TW counter I K busy True (CPost counter Unit) none (callR counter Unit [(0, ⟨0, 65536, 4⟩)] cb "incr" []) (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 1 ⟨[some (.CONST .I32 (uN.«%» 0))], m⟩ [.«LABEL_%{%}%» 1 [] (body ι)]]) := by
  have hE : CxFits .nil 1000 counter.depth := .nil (Nat.le_refl _)
  unfold body; simp only [hm0]
  tw_go
  tw_land
  tw_lock L
  · intro S1 s hz1 hV hO hl1 hsh1 hinv
    rw [hlen] at hl1
    subst hinv
    tw_go
    tw_land
    tw_unlock L to ((sld32 S1 m x0 65540 + 1) % 2 ^ 32) ret [i32v ((sld32 S1 m x0 65540 + 1) % 2 ^ 32)]
    intro S2 hz2 _ _ _ _
    tw_go
    tw_end
  · intro S1 w hw0 hwl hz1 hV hl1
    tw_open
    wpe
    exact ⟨rfl, rfl⟩

end CounterEx.Fn.incr
