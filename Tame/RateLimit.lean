module
public import Tame.Comparison
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! Passage from the block-length estimate to a one-letter estimate. -/

namespace Tame.Info
open Real Filter
open scoped Topology
noncomputable section

def err (ρ : ℝ) (n : ℕ) := √√((n : ℝ)^2 * ρ^n)

theorem err_zero {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    Tendsto (err ρ) atTop (𝓝 0) := by
  unfold err
  simpa only [sqrt_zero] using
    (tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ hρ').sqrt.sqrt

def major (r a R ρ : ℝ) (n : ℕ) :=
  100 * √r * a * err ρ n + √(r * (R + log 2 / n - a))

theorem major_tendsto (r a R : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    Tendsto (major r a R ρ) atTop (𝓝 (√(r * (R - a)))) := by
  have hh : Tendsto (fun n : ℕ => log 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold major
  simpa only [mul_zero, zero_add, add_zero] using
    ((err_zero hρ hρ').const_mul (100 * √r * a)).add
      ((((hh.const_add R).sub_const a).const_mul r).sqrt)

theorem major_dominates {r a R ρ L : ℝ} {n : ℕ} (hr : 0 ≤ r) (hn : 0 < n)
    (hL : L ≤ n * R + log 2) :
    100 * √r * (n * a) * √√(ρ^n) + √(r * (L - n * a)) ≤
      √(n : ℝ) * major r a R ρ n := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [major,err, mul_add, sqrt_mul (sq_nonneg (n : ℝ)), sqrt_sq hp.le, sqrt_mul hp.le]
  apply add_le_add
  · apply le_of_eq
    linear_combination -100 * √r * a * √√(ρ^n) * (Real.sq_sqrt hp.le)
  · rw [← sqrt_mul hp.le]
    apply Real.sqrt_le_sqrt
    have h : (n : ℝ) * (R + log 2 / n - a) = n * R + log 2 - n * a := by
      field_simp
    rw [mul_left_comm, h]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hL _) hr

theorem of_blocks {r a b R ρ d : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (h : ∀ n : ℕ, 0 < n → ∃ L : ℝ, L ≤ n * R + log 2 ∧
      √(n : ℝ) * d ≤
      (100 * √r * (n * a) * √√(ρ^n) + √(r * (L - n * a))) +
      (100 * √r * (n * b) * √√(ρ^n) + √(r * (L - n * b)))) :
    d ≤ √(r * (R - a)) + √(r * (R - b)) := by
  apply ge_of_tendsto ((major_tendsto r a R hρ hρ').add (major_tendsto r b R hρ hρ'))
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨L,hL,hd⟩ := h n hn
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn))
  rw [mul_add]
  exact hd.trans (add_le_add (major_dominates hr hn hL) (major_dominates hr hn hL))

theorem close_rate {r a b H d : ℝ}
    (h : ∀ R : ℝ, H < R → d ≤ √(r * (R - a)) + √(r * (R - b))) :
    d ≤ √(r * (H - a)) + √(r * (H - b)) := by
  have he : Continuous (fun x : ℝ => √(r * (x - a)) + √(r * (x - b))) := by fun_prop
  exact ge_of_tendsto (he.continuousWithinAt (s := Set.Ioi H) (x := H))
    (eventually_mem_nhdsWithin.mono fun x hx => h x hx)

end
end Tame.Info
