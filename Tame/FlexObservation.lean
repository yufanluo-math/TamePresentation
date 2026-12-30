module
public import Tame.Precision

@[expose] public section

/-! Uniform constants for all tables and all leaves. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Table
noncomputable section
open Tame.Precision
variable [Precision]

def toleranceFlex : ℝ := 1 / (1000000*bank)
def depthCoeffFlex (C : ℝ) := (1000000*bank) * (21*C+8)
def multiplierFlex (C : ℝ) := 100 * (depthCoeffFlex C + 2) / toleranceFlex^2
def depthFlex (t : Table) (C : ℝ) := depthCoeffFlex C * t.height

theorem tolerance_posFlex : 0 < toleranceFlex := by
  have hb := bank_pos
  unfold toleranceFlex
  positivity

variable {C : ℝ} (hC : 1 ≤ C) (t : Table)

include hC in
theorem depthCoeff_posFlex : 0 < depthCoeffFlex C := by
  have h : 0 < C := zero_lt_one.trans_le hC
  have hb := bank_pos
  unfold depthCoeffFlex
  positivity

include hC in
theorem multiplier_posFlex : 0 < multiplierFlex C := by
  have h := depthCoeff_posFlex hC
  have h' := tolerance_posFlex
  unfold multiplierFlex
  positivity

include hC in
theorem depth_posFlex : 0 < t.depthFlex C := mul_pos (depthCoeff_posFlex hC) t.height_pos

include hC in
theorem depth_ratioFlex :
    10 * (t.depthFlex C + log t.p.val) + 1 ≤ multiplierFlex C * t.height * toleranceFlex^2 / 2 := by
  have e : multiplierFlex C * t.height * toleranceFlex^2 = 100 * (depthCoeffFlex C + 2) * t.height := by
    have hh := tolerance_posFlex.ne'
    unfold multiplierFlex
    field_simp
  rw [e]
  unfold depthFlex
  linarith only [mul_nonneg (depthCoeff_posFlex hC).le t.height_pos.le,t.height_log,t.height_ge_one]

include hC in
theorem cap_costFlex (ρ : ℚ) :
    (21*C+8) * t.height * scale ρ ≤ t.depthFlex C * scale ρ / (100*bank) := by
  have hb := bank_pos
  have hh := t.height_pos
  have ht := scale_pos ρ
  have hc := zero_lt_one.trans_le hC
  unfold depthFlex depthCoeffFlex
  rw [show (1000000*bank)*(21*C+8)*t.height*scale ρ/(100*bank) =
    10000*(21*C+8)*t.height*scale ρ by field_simp; ring]
  linarith only [mul_pos (mul_pos (show 0 < 21*C+8 by positivity) hh) ht]

include hC in
theorem cap_gapFlex (ρ : ℚ) :
    t.depthFlex C * (actSlot ρ).width * (6 * toleranceFlex) + 6 * (21*C*scale ρ) ≤
      t.depthFlex C * scale ρ / (100*bank) := by
  rw [actSlot_width]
  have hc := zero_lt_one.trans_le hC
  have hx := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t.height_ge_one (show 0 ≤ 21*C+8 by positivity)) (scale_pos ρ).le
  have hb := bank_pos
  unfold depthFlex depthCoeffFlex toleranceFlex
  have eq : (1000000*bank) * (21*C+8) * t.height * scale ρ / (100*bank) =
      10000 * (21*C+8) * t.height * scale ρ := by field_simp; ring
  rw [eq]
  rw [show (1000000*bank)*(21*C+8)*t.height*(scale ρ * 0.1)*(6*(1/(1000000*bank))) =
    (21*C+8)*t.height*(scale ρ * 0.1)*6 by field_simp]
  linarith only [hx,scale_pos ρ,mul_pos hc (scale_pos ρ)]

end
end Tame.Table
