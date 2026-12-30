module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
An exponential bound on the mass discarded in table rounding.
The tilted sum at zero is one. Its derivative is entropy minus the
target rate, so a fixed small positive parameter saves exponentially.
-/

namespace Tame.Info
open Real Filter
open scoped Topology

noncomputable section
variable {A : Type*} [Fintype A]

def entropy (p : A → ℝ) := ∑ a, -(p a) * log (p a)

def tilt (x R t : ℝ) := x * exp (-(log x + R) * t)

def mgf (p : A → ℝ) (R t : ℝ) := ∑ a, tilt (p a) R t

@[simp] theorem mgf_zero {p : A → ℝ} (hp : ∑ a, p a = 1) (R : ℝ) :
    mgf p R 0 = 1 := by simp [mgf,tilt,hp]

theorem mgf_deriv {p : A → ℝ} (hp : ∑ a, p a = 1) (R : ℝ) :
    HasDerivAt (mgf p R) (entropy p - R) 0 := by
  have he : entropy p - R = ∑ a, p a * (-(log (p a) + R)) := by
    calc
      _ = ∑ a, -(p a) * log (p a) - (∑ a, p a) * R := by rw [hp,one_mul,entropy]
      _ = _ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  unfold mgf
  apply HasDerivAt.fun_sum
  intro a _
  unfold tilt
  simpa only [mul_zero, exp_zero, one_mul, mul_one] using!
    (((hasDerivAt_id' (0 : ℝ)).const_mul (-(log (p a) + R))).exp.const_mul (p a))

theorem mgf_small {p : A → ℝ} (hn : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1)
    {R : ℝ} (hR : entropy p < R) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 ≤ mgf p R t ∧ mgf p R t < 1 := by
  have hd := (mgf_deriv hp R).tendsto_slope_zero_right.eventually
    (gt_mem_nhds (sub_neg.mpr hR))
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hu,hv⟩ := (hm.and (he.and hd)).exists
  have h : t⁻¹ * (mgf p R (0+t) - mgf p R 0) < 0 := hv
  rw [zero_add, mgf_zero hp] at h
  refine ⟨t,ht,hu.le, Finset.sum_nonneg fun a _ => mul_nonneg (hn a)
    (exp_pos _).le, ?_⟩
  by_contra! hb
  exact h.not_ge (mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr hb))

theorem loss_le {x a R t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : a ≤ x) (hb : a ≤ exp (-R)) :
    a ≤ tilt x R t := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa [tilt] using ha
  by_cases hc : log x + R ≤ 0
  · exact ha.trans (le_mul_of_one_le_right hx
      (one_le_exp_iff.mpr (mul_nonneg (neg_nonneg.mpr hc) ht)))
  · refine hb.trans ?_
    rw [tilt, ← exp_log h, log_exp, ← exp_add, exp_le_exp]
    nlinarith [mul_nonneg (not_le.mp hc).le (sub_nonneg.mpr hu)]

end
end Tame.Info
