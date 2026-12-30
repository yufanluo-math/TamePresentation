module
public import Tame.Different
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A logarithmic form of the tower formula for the global different. -/
open NumberField Module Real
open scoped NumberField

namespace Tame

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]

noncomputable def rootLog : ℝ := log (discr K).natAbs / finrank ℚ K

theorem absDiscr_pos : 0 < (discr K).natAbs :=
  Int.natAbs_pos.mpr (discr_ne_zero K)

theorem rootLog_nonneg : 0 ≤ rootLog K :=
  div_nonneg (log_nonneg (by exact_mod_cast absDiscr_pos K)) (Nat.cast_nonneg _)

variable [Algebra K L]

theorem discr_factor :
    (discr L).natAbs = (differentIdeal (𝓞 K) (𝓞 L)).absNorm *
      (discr K).natAbs ^ finrank K L :=
  natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)

theorem rootLog_tower :
    rootLog L = rootLog K + log (differentIdeal (𝓞 K) (𝓞 L)).absNorm / finrank ℚ L := by
  have hD := absDiscr_pos L
  rw [discr_factor K L] at hD
  have ha : 0 < ((differentIdeal (𝓞 K) (𝓞 L)).absNorm : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (left_ne_zero_of_mul hD.ne'))
  have hb : 0 < ((discr K).natAbs : ℝ) := Nat.cast_pos.mpr (absDiscr_pos K)
  have hj : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hk : 0 < (finrank K L : ℝ) := Nat.cast_pos.mpr finrank_pos
  rw [rootLog, rootLog, discr_factor K L, Nat.cast_mul, Nat.cast_pow,
    log_mul ha.ne' (pow_ne_zero _ hb.ne'), log_pow, ← finrank_mul_finrank ℚ K L,
    Nat.cast_mul]
  field_simp
  ring

theorem rootLog_le_of_different {N d : ℕ}
    (hD : (differentIdeal (𝓞 K) (𝓞 L)).absNorm ≤ N ^ d) :
    rootLog L ≤ rootLog K + d * log N / finrank ℚ L := by
  have h := absDiscr_pos L
  rw [discr_factor K L] at h
  have hp : 0 < ((differentIdeal (𝓞 K) (𝓞 L)).absNorm : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (left_ne_zero_of_mul h.ne'))
  have hi : ((differentIdeal (𝓞 K) (𝓞 L)).absNorm : ℝ) ≤ (N : ℝ) ^ d := by
    exact_mod_cast hD
  rw [rootLog_tower K L, ← log_pow]
  exact add_le_add_right (div_le_div_of_nonneg_right (log_le_log hp hi) (Nat.cast_nonneg _)) _

theorem rootLog_le_of_uniform_different {N : ℕ} (hN : 0 < N)
    (hD : (differentIdeal (𝓞 K) (𝓞 L)).absNorm ∣ N ^ finrank ℚ L) :
    rootLog L ≤ rootLog K + log N := by
  have ht := rootLog_le_of_different K L (Nat.le_of_dvd (pow_pos hN _) hD)
  have hp : 0 < (finrank ℚ L : ℝ) := Nat.cast_pos.mpr finrank_pos
  rwa [mul_div_cancel_left₀ _ hp.ne'] at ht

theorem rootLog_le_of_tame {N : ℕ} (hN : 0 < N) (ht : TameOver K L N) :
    rootLog L ≤ rootLog K + log N :=
  rootLog_le_of_uniform_different K L hN (absNorm_different_dvd K L ht)

end Tame
