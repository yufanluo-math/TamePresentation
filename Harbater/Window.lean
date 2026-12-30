module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Equal-weight disjoint translates of a single probability density. -/
@[expose] public section
noncomputable section
namespace Harbater.Window
open MeasureTheory Real
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def bump : ContDiffBump (1/2 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
def φ : ℝ → ℝ := bump.normed volume

lemma nonneg (x : ℝ) : 0 ≤ φ x := bump.nonneg_normed _
lemma peak (x : ℝ) : φ x ≤ 2 := by
  apply (bump.normed_le_div_measure_closedBall_rIn volume x).trans
  rw [Real.volume_real_closedBall bump.rIn_pos.le]
  norm_num [bump]

lemma live {x : ℝ} (h : φ x ≠ 0) : 0 < x ∧ x < 1 := by
  change x ∈ Function.support (bump.normed volume) at h
  rw [bump.support_normed_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at h
  change -(1/2:ℝ) < x - 1/2 ∧ x - 1/2 < 1/2 at h
  constructor <;> linarith

def off (i : ℕ) : ℝ := 4+i
def u (n : ℕ) (t : ℝ) : ℝ := 4 / n * ∑ i ∈ Finset.range n, φ (t - off i)

variable {n : ℕ} {t : ℝ}

lemma u_nonneg (n : ℕ) (t : ℝ) : 0 ≤ u n t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => nonneg _)

lemma u_live (h : u n t ≠ 0) : 4 < t ∧ t < 4 + n := by
  obtain ⟨i,hi,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have h₁ := live hi'
  have h₂ : (i:ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
  unfold off at h₁
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]

lemma disjoint {i j : ℕ} (hi : φ (t-off i) ≠ 0) (hj : φ (t-off j) ≠ 0) : i = j := by
  have h := live hi
  have k := live hj
  unfold off at h k
  rcases lt_trichotomy i j with h' | h' | h'
  · have : (i:ℝ) + 1 ≤ j := by exact_mod_cast h'
    linarith
  · exact h'
  · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast h'
    linarith

lemma u_le (n : ℕ) (t : ℝ) : u n t ≤ 8/n := by
  by_cases h : u n t = 0
  · rw [h]; positivity
  obtain ⟨i,hi,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  unfold u
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji =>
    by_contra fun hj => hji (disjoint hj hi'))]
  exact (mul_le_mul_of_nonneg_left (peak _) (by positivity : (0:ℝ) ≤ 4/n)).trans_eq
    (by ring)

lemma u_int (n : ℕ) : Integrable (u n) := by
  unfold u
  exact (integrable_finsetSum _ fun i _ =>
    (bump.integrable_normed (μ:=volume)).comp_sub_right (off i)).const_mul _

lemma u_mass (hn : 0 < n) : ∫ t, u n t = 4 := by
  unfold u
  rw [integral_const_mul,integral_finsetSum]
  · simp only [φ, integral_sub_right_eq_self, bump.integral_normed,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,mul_one]
    exact div_mul_cancel₀ _ (by positivity)
  · exact fun i _ => (bump.integrable_normed (μ:=volume)).comp_sub_right (off i)

lemma u_smooth (n : ℕ) : ContDiff ℝ ∞ (u n) := by
  unfold u
  exact contDiff_const.mul (ContDiff.sum (fun i _ =>
    bump.contDiff_normed.comp (contDiff_id.sub contDiff_const)))

lemma u_compact (n : ℕ) : HasCompactSupport (u n) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=(4:ℝ)) (b:=4+n))
  intro t ht
  exact by_contra fun h => ht ⟨(u_live h).1.le,(u_live h).2.le⟩

def weighted (n : ℕ) (t : ℝ) := exp t * u n t
lemma weighted_int (n : ℕ) : Integrable (weighted n) :=
  (Real.continuous_exp.mul (u_smooth n).continuous).integrable_of_hasCompactSupport
    (u_compact n).mul_left

lemma weighted_le (hn : 0 < n) : ∫ t, weighted n t ≤ 4 * exp (4+n) := by
  have k : ∀ t, weighted n t ≤ exp (4+n) * u n t := by
    intro t
    unfold weighted
    by_cases h : u n t = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (u_live h).2.le) (u_nonneg ..)
  refine (integral_mono (weighted_int n) ((u_int n).const_mul _) k).trans_eq ?_
  rw [integral_const_mul,u_mass hn,mul_comm]

end Harbater.Window
