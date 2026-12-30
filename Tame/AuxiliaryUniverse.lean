module
public import Tame.CocycleUniverse

@[expose] public section

/-! Transfer the estimate with a specified auxiliary prime without changing the constant. -/
open NumberField Real
open scoped NumberField
namespace Tame
universe u v

theorem auxiliary_estimate_universe {C : ℝ} (h : AuxiliaryEstimate.{0,0} C) :
    AuxiliaryEstimate.{u,v} C := by
  intro L _ _ _ hi p hp hp2 hu A _ _ ρ
  let f : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let M := f.fieldRange
  let e : L ≃ₐ[ℚ] M := f.equivFieldRange
  have : Module.Finite ℚ M := Module.Finite.equiv e.toLinearEquiv
  have : NumberField M := NumberField.of_module_finite ℚ M
  have : IsGalois ℚ M := IsGalois.of_algEquiv e
  have hi' : ∃ i : M, i^2 = -1 := by
    obtain ⟨x,hx⟩ := hi
    exact ⟨e x, by rw [← map_pow,hx,map_neg,map_one]⟩
  have hu' : Algebra.IsUnramifiedIn (𝓞 M) (Ideal.span {(p : ℤ)}) := by
    apply (not_dvd_discr_iff_isUnramifiedIn M (𝓞 M) (Nat.prime_iff_prime_int.mp hp)).mp
    rw [← discr_eq_discr_of_algEquiv L e]
    exact (not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) (Nat.prime_iff_prime_int.mp hp)).mpr hu
  obtain ⟨B,_,_,⟨j⟩⟩ := small_coefficient A
  have t := Z1.transport e.autCongr j ρ
  refine (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ t.injective))).trans ?_
  have b := h M hi' p hp hp2 hu' _ (Z1.transportAction e.autCongr j ρ)
  rw [← Nat.card_congr j.toEquiv] at b
  rw [heightP, rootLog_congr e]
  exact b

end Tame
