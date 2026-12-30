module
public import Tame.Discard
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! Marginal lower bounds and the choice of a power of two for rounding. -/

namespace Tame.Rounding
open Real Info
noncomputable section

variable {Ω A C : Type*} [Finite Ω] [Nonempty Ω] [Fintype C] [Finite A]

omit [Fintype C] in
theorem mass_marginal {r : Ω → A} (hr : Uniform r) (z : Ω → C)
    (f : C → A) (h : ∀ w, f (z w) = r w) (c : C) :
    mass z c ≤ (Nat.card A : ℝ)⁻¹ := by
  have hf : Nat.card (Fib z c) ≤ Nat.card (Fib r (f c)) :=
    Nat.card_le_card_of_injective (fun w => ⟨w.1, (h w.1).symm.trans (congrArg f w.2)⟩)
      fun _ _ e => Subtype.ext (congrArg (fun t : Fib r (f c) => t.1) e)
  have hn : Nonempty A := Nonempty.map r inferInstance
  rw [mass, ← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_pos.mpr Nat.card_pos), one_mul, ← Nat.cast_mul, Nat.cast_le]
  exact (Nat.mul_le_mul_right _ hf).trans_eq (hr (f c))

theorem entropy_marginal {r : Ω → A} (hr : Uniform r) (z : Ω → C)
    (f : C → A) (h : ∀ w, f (z w) = r w) :
    log (Nat.card A) ≤ entropy (mass z) := by
  calc
    _ = (∑ c, mass z c) * log (Nat.card A) := by rw [mass_sum,one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro c _
      rcases (mass_nn z c).eq_or_lt with hz|hp
      · simp [← hz]
      have hl := log_le_log hp (mass_marginal hr z f h c)
      rw [log_inv] at hl
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) hp.le

omit [Finite A] in
theorem power_divisor {a k : ℕ} (ha : Nat.card A = 2^a)
    (n : ℕ) (hle : n * log (Nat.card A) ≤ log ((2^k : ℕ) : ℝ)) :
    Nat.card (Fin n → A) ∣ 2^k := by
  rw [Nat.card_fun, Nat.card_fin, ha, ← pow_mul]
  rw [ha, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, log_pow, log_pow] at hle
  apply pow_dvd_pow
  have h : ((a*n : ℕ) : ℝ) ≤ k := by
    rw [Nat.cast_mul]
    apply le_of_mul_le_mul_right _ (log_pos (show (1 : ℝ) < 2 by norm_num))
    linarith
  exact_mod_cast h

theorem dyadic_rate {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ∃ k : ℕ, n * R ≤ log ((2^k : ℕ) : ℝ) ∧ log ((2^k : ℕ) : ℝ) ≤ n * R + log 2 := by
  obtain ⟨k,hk,hu⟩ := exists_nat_pow_near (one_le_exp_iff.mpr (mul_nonneg
    (Nat.cast_nonneg n) hR)) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨k+1, ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, le_log_iff_exp_le (by positivity)]
    exact hu.le
  · rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, log_mul (by positivity) (by norm_num)]
    exact add_le_add_left ((log_le_log (by positivity) hk).trans_eq (log_exp _)) _

end
end Tame.Rounding
