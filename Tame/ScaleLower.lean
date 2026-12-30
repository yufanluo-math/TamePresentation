module
public import Tame.TestFamily

@[expose] public section

/-! Real normalization and choice of a sufficiently large finite prefix. -/
open Real
namespace Tame.Comparison

theorem cost_eq {n e b : ℝ} (hn : 0 ≤ n) (he : 0 < e) :
    √(n*b) * √(n*e) = n * e * √(b/e) := by
  rw [sqrt_mul hn,sqrt_mul hn,sqrt_div' _ he.le]
  have he' := sqrt_pos.mpr he
  have hn' := sq_sqrt hn
  have h' := sq_sqrt he.le
  field_simp
  calc
    _ = (√n)^2 * (√e)^2 * √b := by ring
    _ = _ := by rw [hn',h']; ring

theorem normalize_lower {n e b α θ δ h v : ℝ}
    (hn : 0 < n) (he : 0 < e) (ha : 0 < α) (hh : 0 < h)
    (hd : α ≤ δ * (2*h))
    (hv : -θ * (n*e) - n*e / (2*h) - 2 * √(n*b) * √(n*e) ≤ v) :
    -α * θ - 2 * α * √(b/e) ≤ ((α * (√e)⁻¹) * (√e)⁻¹ * v) / n + δ := by
  have he' := sqrt_pos.mpr he
  have e1 : ((α * (√e)⁻¹) * (√e)⁻¹ * v) / n = α * v / (n*e) := by
    rw [mul_assoc α,← mul_inv,← sq,sq_sqrt he.le]
    ring
  rw [e1]
  rw [mul_assoc 2,cost_eq hn.le he] at hv
  have hv' := mul_le_mul_of_nonneg_left hv ha.le
  have ha' : α * (n*e / (2*h)) ≤ δ * (n*e) := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_right hd (mul_pos hn he).le using 1
    ring
  rw [← sub_le_iff_le_add,le_div_iff₀ (mul_pos hn he)]
  linarith only [hv',ha']

theorem large_prefix {α δ : ℝ} (ha : 0 < α) (hd : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ α ≤ δ * (2*h) := by
  refine ⟨α / (2 * δ), by positivity, le_of_eq ?_⟩
  field_simp

end Tame.Comparison
