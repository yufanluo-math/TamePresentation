module
public import Tame.SharpBinBudget

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FixedPacking
open Real

lemma tiny (p : Tune) : scale p (steps p) ≤ 1 / p.P^105 := by
  have hp := p.P_pos
  have hr : 1 / p.P^61 ≤ log (ratio p) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (ratio_pos p))
    rw [show 1 - (ratio p)⁻¹ = increment p / ratio p by
      have := ratio_pos p
      field_simp
      unfold ratio
      ring]
    money
  rw [← log_le_log_iff (scale_pos p _) (by positivity), scale, log_pow, log_inv, one_div,
    log_inv, log_pow, mul_neg, neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
  money

end OAI.NumberTheory.ShaFiniteness.FixedPacking
