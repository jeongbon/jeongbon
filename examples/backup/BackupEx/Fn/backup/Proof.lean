import BackupEx.Fn.backup.Deps
import BackupEx.Mem
import Jeongbon.Tool.Io

/-! # `backup`: 열고, 끝까지 베끼고, 닫고, 시간을 잰다 -/

namespace BackupEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

jb_io BackupEx.Fn.backup
  requires args = [] ∧ Mem m S
  ensures Mem m S' ∧ Copied w w' vs
  by
    jb_split
    hw_go
    hw_step c_backup_now
    rintro _ s1 _ ⟨hF1, t0, rfl, ht0, hM1, -, rfl⟩ hz1 - -
    hw_go
    hw_step (c_backup_open 1048576 0 2)
    · rw [hM1.2.2.1]; exact .inl rfl
    rintro _ s2 _ ⟨hF2, a, rfl, ha, -, hM2, rfl⟩ hz2 - -
    rw [hM1.2.2.1]
    hw_go
    hw_step (c_backup_open 1048584 9 64)
    · rw [hM2.2.2.2]; exact .inr rfl
    rintro _ s3 _ ⟨hF3, b, rfl, hb, hab, hM3, rfl⟩ hz3 - -
    rw [hM2.2.2.2]
    have hR := Run.start hab
    hw_go
    refine hw_ever (S := prog) (fun (w1 : Wasi.World) s ls => ∃ x, ls = [some (i64 t0), some (i32c a), some (i32c b), some (i32c x)] ∧ x < 2 ^ 32 ∧ s.FUNCS = S.FUNCS ∧ Run a b t0 w w1 ∧ Mem m s)
      (by assumption) ⟨0, rfl, by omega, hF3, hR, hM3⟩ ?_
    rintro Ψ hΨ w4 s4 _ ⟨x, rfl, hx, hF4, hR4, hM4⟩ hz4 ih
    unfold i32c i64 at *
    hw_in
    hw_step (c_backup_read a)
    · exact hR4.from_
    rintro _ s5 _ ⟨hF5, n, rfl, hn, hM5, rfl⟩ hz5 - -
    by_cases h0 : n = 0
    · subst h0
      hw_go
      hw_step (c_backup_close a)
      · exact Option.isSome_iff_exists.mpr ⟨_, opened_read hR4.from_⟩
      rintro _ s6 _ ⟨hF6, rfl, hM6, rfl⟩ hz6 - -
      hw_go
      hw_step (c_backup_close b)
      · exact opened_close (opened_read hR4.to_) hR4.ne
      rintro _ s7 _ ⟨hF7, rfl, hM7, rfl⟩ hz7 - -
      hw_go
      hw_step c_backup_now
      rintro w8 s8 _ ⟨hF8, t1, rfl, ht1, hM8, hmo, hw8⟩ hz8 - -
      hw_go
      hw_end_by hΨ
      obtain ⟨l, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hR4.last (by decide) hmo hw8
      exact ⟨hF8, hM8, l, a, b, t0, t1, h1, h2, h3, h4, h5, h6, h7, h8, by rw [show (2 ^ 64 + t1 - t0) % 2 ^ 64 = t1 - t0 by omega]; rfl⟩
    · hw_go
      hw_step (c_backup_write_all b n)
      · exact opened_read hR4.to_
      · rintro w6 s6 _ ⟨hF6, rfl, hM6, hW6⟩ hz6 - -
        hw_go
        refine ih w6 s6 _ ?_ ⟨n, rfl, by omega, hF6, hR4.copied hW6, hM6⟩ (by assumption)
        exact hW6.moved

end BackupEx
