module
public import Tame.Rounding
public import Tame.Information
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Finite laws, independence and the error bound for rounded tables. -/
namespace Tame.Rounding
open Real Info
noncomputable section

variable {Ω A : Type*}

def mass (r : Ω → A) (a : A) : ℝ := Nat.card (Fib r a) / (Nat.card Ω : ℝ)

theorem mass_nn (r : Ω → A) (a : A) : 0 ≤ mass r a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem mass_sum [Finite Ω] [Nonempty Ω] [Fintype A] (r : Ω → A) :
    ∑ a, mass r a = 1 := by
  unfold mass
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Nat.card_sigma, Nat.card_congr
    (Equiv.sigmaFiberEquiv r), div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

def copies (r : Ω → A) (n : ℕ) : (Fin n → Ω) → Fin n → A :=
  fun v i => r (v i)

def copyFib (r : Ω → A) (n : ℕ) (a : Fin n → A) :
    Fib (copies r n) a ≃ ∀ i, Fib r (a i) where
  toFun v i := ⟨v.1 i, congrFun v.2 i⟩
  invFun v := ⟨fun i => (v i).1, funext fun i => (v i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mass_copies (r : Ω → A) (n : ℕ) (a : Fin n → A) :
    mass (copies r n) a = ∏ i, mass r (a i) := by
  unfold mass
  rw [Nat.card_congr (copyFib r n a), Nat.card_pi, Nat.card_fun, Nat.card_fin,
    Nat.cast_pow, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem uniform_copies {r : Ω → A} (hr : Uniform r) (n : ℕ) :
    Uniform (copies r n) := by
  intro a
  rw [Nat.card_congr (copyFib r n a), Nat.card_pi, Nat.card_fun, Nat.card_fun, Nat.card_fin]
  have h := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => hr (a i))
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using h

theorem tilt_prod {n : ℕ} (x : Fin n → ℝ) (R t : ℝ) :
    tilt (∏ i, x i) (n * R) t = ∏ i, tilt (x i) R t := by
  by_cases hz : ∃ i, x i = 0
  · obtain ⟨i,h⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h, Finset.prod_eq_zero (Finset.mem_univ i)
      (show tilt (x i) R t = 0 by simp [h,tilt])]
    simp [tilt]
  push Not at hz
  unfold tilt
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Real.log_prod (fun i _ => hz i),
    ← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem mgf_copies [Fintype A] (r : Ω → A) (n : ℕ) (R t : ℝ) :
    mgf (mass (copies r n)) (n * R) t = mgf (mass r) R t ^ n := by
  unfold mgf
  simp_rw [mass_copies, tilt_prod]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => A) (fun _ a => tilt (mass r a) R t), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end
end Tame.Rounding
