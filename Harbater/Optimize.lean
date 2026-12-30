module
public import Harbater.Price
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Optimizing a uniform one-parameter estimate, including empty support. -/
@[expose] public section
noncomputable section
open Real

namespace Harbater

def target (x : ℝ) := 1 + x / log (2+x)
def time (x : ℝ) := 1 + log (2+x) / 4

theorem log_lower {x : ℝ} (hx : 0 ≤ x) : (1:ℝ)/2 ≤ log (2+x) := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at h
  exact le_trans (by linarith) (Real.log_le_log (by norm_num) (le_add_of_nonneg_right hx))

theorem target_ge {x : ℝ} (hx : 0 ≤ x) : 1 ≤ target x :=
  le_add_of_nonneg_right (div_nonneg hx (le_trans (by norm_num) (log_lower hx)))

theorem time_ge {x : ℝ} (hx : 0 ≤ x) : 1 ≤ time x := by
  unfold time
  linarith [log_lower hx]

theorem expensive {x : ℝ} (hx : 0 ≤ x) :
    exp (2 * time x) ≤ 8 * exp 2 * target x := by
  let u := log (2+x)
  have hu : 1/2 ≤ u := log_lower hx
  have hp : 0 < u := by linarith
  have h : exp (u/2) * exp (u/2) = 2+x := by
    rw [← exp_add, add_halves, Real.exp_log (show 0 < 2 + x by linarith)]
  have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u/2)) (exp_pos (u/2)).le
  rw [h] at h'
  have h'' : exp (u/2) ≤ 8 * target x := by
    change _ ≤ 8 * (1 + x/u)
    rw [mul_add, ← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hp]
    nlinarith only [h',hu,hx,exp_pos (u/2)]
  rw [show 2 * time x = 2 + u/2 by unfold time u; ring, exp_add]
  exact (mul_le_mul_of_nonneg_left h'' (exp_pos 2).le).trans_eq (by ring)

theorem optimize {a C x d : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (h : ∀ n : ℝ, 1 ≤ n → d ≤ (a/n) * x + C * exp (2*n)) :
    d ≤ (4*a + 8*exp 2*C) * target x := by
  have hu : 0 < log (2+x) := by linarith [log_lower hx]
  have ht : 0 < time x := by linarith [time_ge hx]
  have hdiv : a / time x ≤ 4*a / log (2+x) := by
    rw [div_le_div_iff₀ ht hu]
    unfold time
    linarith
  have hmul := mul_le_mul_of_nonneg_right hdiv hx
  have h1 : a/time x*x ≤ 4*a*target x := by
    apply hmul.trans
    unfold target
    rw [mul_add, div_mul_eq_mul_div, ← mul_div_assoc]
    exact le_add_of_nonneg_left (by positivity)
  exact (h _ (time_ge hx)).trans
    ((add_le_add h1 (mul_le_mul_of_nonneg_left (expensive hx) hC)).trans_eq (by ring))

theorem epsilon {a C x d ε : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (he : 0 < ε)
    (h : ∀ n : ℝ, 1 ≤ n → d ≤ (a/n) * x + C * exp (2*n)) :
    d ≤ ε*x + C * exp (2 * (1+a/ε)) := by
  have hn : 1 ≤ 1+a/ε := le_add_of_nonneg_right (div_nonneg ha he.le)
  apply (h _ hn).trans
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hx) le_rfl
  rw [div_le_iff₀ (show 0 < 1+a/ε by linarith), mul_add, mul_div_cancel₀ _ he.ne']
  linarith

#print axioms optimize
#print axioms epsilon

end Harbater
