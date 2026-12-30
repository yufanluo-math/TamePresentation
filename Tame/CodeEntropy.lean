module
public import Tame.Entropy
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Explicit lossless descriptions of joint readings. -/

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Rounding
open Info

variable {Ω A B : Type*} [Fintype Ω] [Nonempty Ω] [Fintype A] [Fintype B]

omit [Nonempty Ω] in
theorem mean_fiber (z : Ω → A) (f : A → ℝ) :
    (∑ x, f (z x)) / Nat.card Ω = ∑ a, mass z a * f a := by
  classical
  rw [← Fintype.sum_fiberwise' z f, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mass, Nat.card_eq_fintype_card
    (α := Fib z a), div_mul_eq_mul_div]

omit [Nonempty Ω] in
theorem entropy_mean (z : Ω → A) :
    entropy (mass z) = (∑ x, -log (mass z (z x))) / Nat.card Ω := by
  rw [mean_fiber z (fun a => -log (mass z a))]
  simp [entropy]

theorem entropy_refine (x : Ω → A) (y : Ω → B)
    (h : ∀ u v, x u = x v → y u = y v) :
    entropy (mass y) ≤ entropy (mass x) := by
  rw [entropy_mean, entropy_mean]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro a _
  have he : Nat.card (Fib x (x a)) ≤ Nat.card (Fib y (y a)) :=
    Nat.card_le_card_of_injective (fun t => ⟨t.1, h _ _ t.2⟩)
      fun _ _ e => Subtype.ext (congrArg (fun z : Fib y (y a) => z.1) e)
  have hn : Nonempty (Fib x (x a)) := ⟨⟨a,rfl⟩⟩
  apply neg_le_neg
  apply log_le_log
  · unfold mass
    exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)

theorem entropy_cross (x : Ω → A) (q : A → ℝ) (hq : ∀ a, 0 < q a) (hs : ∑ a, q a ≤ 1) :
    entropy (mass x) ≤ (∑ u, -log (q (x u))) / Nat.card Ω := by
  rw [mean_fiber x (fun a => -log (q a))]
  have h (a) : -mass x a * log (mass x a) ≤
      mass x a * -log (q a) + (q a - mass x a) := by
    rcases (mass_nn x a).eq_or_lt with hz|hp
    · simpa [← hz] using (hq a).le
    have hh := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (div_pos (hq a) hp)) hp.le
    rw [log_div (hq a).ne' hp.ne', sub_mul (_ / _), div_mul_cancel₀ _ hp.ne'] at hh
    linarith
  apply (Finset.sum_le_sum (s := Finset.univ) fun a _ => h a).trans
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, mass_sum]
  exact add_le_of_nonpos_right (sub_nonpos.mpr hs)

theorem entropy_bound (x : Ω → A) : entropy (mass x) ≤ log (Nat.card A) := by
  have : Nonempty A := Nonempty.map x inferInstance
  have ha : 0 < (Nat.card A : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have ho : 0 < (Nat.card Ω : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have h := entropy_cross x (fun _ => (Nat.card A : ℝ)⁻¹) (fun _ => inv_pos.mpr ha)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, mul_inv_cancel₀ ha.ne'])
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, log_inv, neg_neg, mul_div_cancel_left₀ _ ho.ne'] at h
  exact h

end Tame.Rounding
