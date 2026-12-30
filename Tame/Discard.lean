module
public import Tame.Distribution
public import Tame.Transport

@[expose] public section

/-! The discarded mass is bounded by a power of a single-letter moment. -/

namespace Tame.Rounding
open Real Info
noncomputable section

variable {Ω A B C : Type*}

theorem part_gap [Finite Ω] [Nonempty Ω] (r : Ω → A) (a : A) {k : ℕ} (hk : 0 < k) :
    mass r a - parts r k a / (k : ℝ) ≤ (k : ℝ)⁻¹ := by
  have hi : Nat.card (Fib r a) * k < (parts r k a + 1) * Nat.card Ω :=
    (Nat.div_lt_iff_lt_mul Nat.card_pos).mp (Nat.lt_succ_self _)
  have h : (Nat.card (Fib r a) : ℝ) * k < ((parts r k a : ℝ) + 1) * Nat.card Ω :=
    by exact_mod_cast hi
  rw [sub_le_iff_le_add, ← one_div, ← add_div, mass, add_comm (1 : ℝ)]
  exact (div_le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr hk)).mpr h.le

theorem discard [Finite Ω] [Nonempty Ω] [Fintype A] (r : Ω → A)
    {k : ℕ} (hk : 0 < k) {R t : ℝ} (h : R ≤ log k) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 - Nat.card (Good r k) / (k : ℝ) ≤ mgf (mass r) R t := by
  have hm : Nat.card (Good r k) = ∑ a, parts r k a := by
    rw [Good, Nat.card_sigma]
    simp only [Nat.card_fin]
  rw [hm, Nat.cast_sum, Finset.sum_div, ← mass_sum r, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro a _
  apply loss_le (mass_nn r a) ht hu (sub_le_self _ (by positivity))
  refine (part_gap r a hk).trans ?_
  have he := exp_le_exp.mpr (neg_le_neg h)
  rwa [exp_neg, exp_log (Nat.cast_pos.mpr hk)] at he

def unpair (A B : Type*) (n : ℕ) : (Fin n → A × B) ≃ (Fin n → A) × (Fin n → B) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun y := fun i => (y.1 i,y.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem mass_unpair (x : Ω → A) (y : Ω → B) (n : ℕ) (v : Fin n → A × B) :
    mass (joint (copies x n) (copies y n)) (unpair A B n v) =
      mass (copies (joint x y) n) v := by
  have e : Fib (joint (copies x n) (copies y n)) (unpair A B n v) ≃
      Fib (copies (joint x y) n) v :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun w => by
      change unpair A B n (copies (joint x y) n w) = unpair A B n v ↔ _
      exact (unpair A B n).injective.eq_iff)
  rw [mass, mass, Nat.card_congr e]

theorem discard_copies [Finite Ω] [Nonempty Ω] [Fintype A] [Fintype B]
    (x : Ω → A) (y : Ω → B) (n : ℕ)
    {k : ℕ} (hk : 0 < k) {R t : ℝ} (h : n * R ≤ log k) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 - Nat.card (Good (joint (copies x n) (copies y n)) k) / (k : ℝ) ≤
      mgf (mass (joint x y)) R t ^ n := by
  refine (discard _ hk h ht hu).trans_eq ?_
  rw [← mgf_copies]
  unfold mgf
  exact (Fintype.sum_equiv (unpair A B n) _ _ (fun v => by rw [mass_unpair])).symm

end
end Tame.Rounding
