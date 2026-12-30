/- Adapted from OpenAI Math, ShaFiniteness/Thermal/Bin/Budget.lean, Apache-2.0.
   Revision 25d68c071b48. Modified to use the fixed-cardinality parameters
   of Tame.SharpCore. See verification/OPENAI-LICENSE. -/
module
public import Tame.SharpFlagProbe

@[expose] public section

/-!
## The multiscale budget
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.FixedPacking
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped BigOperators

/-- The number of scales is large relative to the inverse spacing. -/
@[money_unfold] def steps (p : Tune) : ℕ := ⌈p.P ^ 110⌉₊

abbrev Scales (p : Tune) := Fin (steps p + 1)

def scale (p : Tune) (n : ℕ) : ℝ := (ratio p)⁻¹ ^ n

lemma scale_pos (p : Tune) (n : ℕ) : 0 < scale p n := pow_pos (inv_pos.mpr (ratio_pos _)) _

lemma scale_anti (p : Tune) : Antitone (scale p) :=
  fun _ _ h => pow_le_pow_of_le_one (inv_pos.mpr (ratio_pos _)).le
    (inv_le_one_of_one_le₀ (ratio_gt_one p).le) h

lemma scale_zero (p : Tune) : scale p 0 = 1 := pow_zero _

lemma scale_succ (p : Tune) (n : ℕ) : ratio p * scale p (n+1) = scale p n := by
  rw [scale, pow_succ', ← mul_assoc, mul_inv_cancel₀ (ratio_pos p).ne', one_mul]; rfl

lemma scale_le (p : Tune) (n : ℕ) : scale p n ≤ 1 :=
  (scale_anti p n.zero_le).trans_eq (scale_zero p)

namespace Lab
universe u
variable {p : Tune} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  (X Y P : Lab p ι L)

/-- The budget inequality: average normalized thermal increment
and auxiliary guessing budget. -/
def Pays (t : ℝ) (I : Seg L) : Prop :=
  (𝔼 n : Scales p,
    ((X.kick (t * scale p n) P).game.value I - X.game.value I) / (t * scale p n)^2)
    + toll p * (Y.game.value I / N ι ^ θ p) <
  (1/2 + 3*δ p + toll p * (1-margin p)) * X.game.value I

variable {X Y P} {t : ℝ} {I : Seg L}

lemma Pays.move (h : X.Pays Y P t I) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    (X.move r c).Pays (Y.move r c) P t I := by
  unfold Pays at *
  have hv (Z : Lab p ι L) := (Z.rebase r hc).value I
  simp_rw [move_kick, hv, ← mul_sub, mul_div_assoc, ← Finset.mul_expect, mul_left_comm (toll p) c, ← mul_add c]
  exact (mul_lt_mul_of_pos_left h hc).trans_eq (mul_left_comm ..)

variable [Nonempty ι]

lemma Pays.pos (h : X.Pays Y P t I) : 0 < X.game.value I := by
  by_contra! hn
  unfold Pays at h
  simp only [le_antisymm hn (X.game.value_nn _), sub_zero, mul_zero] at h
  exact h.not_ge (add_nonneg
    (avg_nn fun _ => div_nonneg (Game.value_nn ..) (sq_nonneg _))
    (mul_nonneg (toll_pos p).le (div_nonneg (Game.value_nn ..) (rpow_nonneg (N_pos _).le _))))

lemma Pays.split (h : X.Pays Y P t I) {z x} (ho : X.game.Opt I z x) :
    X.Pays Y P t (I.left ho.mem) ∨ X.Pays Y P t (I.right ho.mem) := by
  unfold Pays at *
  by_contra! hn
  have b := add_le_add hn.1 hn.2
  rw [← mul_add, ho.value_split, add_add_add_comm, ← Finset.expect_add_distrib, ← mul_add, ← add_div] at b
  refine h.not_ge (b.trans (add_le_add (avg_le fun n => ?_) ?_))
  · rw [← add_div, sub_add_sub_comm, ho.value_split]
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      ((kick X _ P).game.budget.split _ ho.mem) _) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Y.game.budget.split _ ho.mem) (rpow_nonneg (N_pos _).le _)) (toll_pos p).le

end Lab

lemma small_exp {p : Tune} {s : ℝ} (hs : 0 < s) (hs' : s ≤ δ p) :
    exp ((1/2 + δ p) * s^2) ≤ 1 + (1/2 + 2*δ p) * s^2 := by
  have := δ_pos p
  have h : (1/2 + δ p) * s^2 < 1 := by money
  refine (exp_bound_div_one_sub_of_interval (by positivity) h).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr h)]
  have b : (1/2 + 2*δ p) * (1/2 + δ p) * s^2 ≤ δ p := by money
  linear_combination s ^ 2 * b

end OAI.NumberTheory.ShaFiniteness.FixedPacking
