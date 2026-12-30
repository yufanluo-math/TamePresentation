module
public import Tame.CostBound

@[expose] public section

/-! Uniform constants for all tables and all leaves. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Table
noncomputable section

def tolerance : ℝ := 1 / 10^110
def depthCoeff (C : ℝ) := 10^110 * (21*C+8)
def multiplier (C : ℝ) := 100 * (depthCoeff C + 2) / tolerance^2
def depth (t : Table) (C : ℝ) := depthCoeff C * t.height

theorem tolerance_pos : 0 < tolerance := by unfold tolerance; positivity

variable {C : ℝ} (hC : 1 ≤ C) (t : Table)

include hC in
theorem depthCoeff_pos : 0 < depthCoeff C := by
  have h : 0 < C := zero_lt_one.trans_le hC
  unfold depthCoeff
  positivity

include hC in
theorem multiplier_pos : 0 < multiplier C := by
  have h := depthCoeff_pos hC
  have h' := tolerance_pos
  unfold multiplier
  positivity

include hC in
theorem depth_pos : 0 < t.depth C := mul_pos (depthCoeff_pos hC) t.height_pos

include hC in
theorem depth_ratio :
    10 * (t.depth C + log t.p.val) + 1 ≤ multiplier C * t.height * tolerance^2 / 2 := by
  have e : multiplier C * t.height * tolerance^2 = 100 * (depthCoeff C + 2) * t.height := by
    have hh := tolerance_pos.ne'
    unfold multiplier
    field_simp
  rw [e]
  unfold depth
  linarith only [mul_nonneg (depthCoeff_pos hC).le t.height_pos.le,t.height_log,t.height_ge_one]

include hC in
theorem cap_cost (ρ : ℚ) :
    (21*C+8) * t.height * scale ρ ≤ t.depth C * scale ρ / 10^102 := by
  have hz := mul_pos (t.depth_pos hC) (scale_pos ρ)
  unfold depth depthCoeff at *
  linarith only [hz]

include hC in
theorem cap_gap (ρ : ℚ) :
    t.depth C * (actSlot ρ).width * (6 * tolerance) + 6 * (21*C*scale ρ) ≤
      t.depth C * scale ρ / 10^102 := by
  rw [actSlot_width]
  have hc := zero_lt_one.trans_le hC
  have hx := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t.height_ge_one (show 0 ≤ 21*C+8 by positivity)) (scale_pos ρ).le
  unfold depth depthCoeff tolerance
  linarith only [hx,scale_pos ρ,mul_pos hc (scale_pos ρ)]

end
end Tame.Table
