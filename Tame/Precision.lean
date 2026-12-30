module
public import Tame.UpperBound

@[expose] public section

/-! The thermal and clipping scales can be chosen for any desired
accuracy. No bound on the array length enters this choice. -/
noncomputable section
namespace Tame

class Precision where
  eps : ℝ
  radius : ℝ
  bank : ℝ
  eps_pos : 0 < eps
  radius_pos : 0 < radius
  bank_pos : 0 < bank
  err : (1e6 : ℝ) / radius^6 ≤ (eps/2)^2
  trade : 2 * ((radius + radius) / bank) + eps/2 ≤ eps

namespace Precision
theorem choose (ε : ℝ) (he : 0 < ε) : ∃ p : Precision, @eps p = ε := by
  let r := 1 + 2000 / ε
  have h1 : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hr : 0 < r := zero_lt_one.trans_le h1
  let b := 1 + 8 * r / ε
  have hb : 0 < b := by unfold b; positivity
  refine ⟨⟨ε,r,b,he,hr,hb,?_,?_⟩,rfl⟩
  · have hl : 2000 ≤ r * ε := (div_le_iff₀ he).mp (le_add_of_nonneg_left zero_le_one)
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2000) hl 2
    have hp := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by decide : 2 ≤ 6))
      (sq_nonneg ε)
    rw [div_le_iff₀ (by positivity)]
    norm_num at hs ⊢
    nlinarith only [hs,hp]
  · have hm : 8*r ≤ b*ε := (div_le_iff₀ he).mp (le_add_of_nonneg_left zero_le_one)
    field_simp
    linarith only [hm]

variable [Precision]

def reach := radius + radius
def slack := eps / 2
theorem reach_pos : 0 < reach := add_pos radius_pos radius_pos
theorem slack_pos : 0 < slack := half_pos eps_pos

end Precision
end Tame
end
