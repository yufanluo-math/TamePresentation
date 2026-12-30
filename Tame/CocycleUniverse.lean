module
public import Tame.SectionOne

@[expose] public section

/-! Transfer of the arithmetic estimate with no change of constant.
Neither the field nor the coefficient group needs a smallness hypothesis. -/
namespace Tame
open Function Real
universe u v

namespace Z1
variable {G H A B : Type*} [Group G] [Group H] [Group A] [Group B]
  (f : G ≃* H) (e : A ≃* B) (ρ : G →* MulAut A)

def transportAction : H →* MulAut B :=
  (MulAut.congr e).toMonoidHom.comp (ρ.comp f.symm.toMonoidHom)

def transport : Z1 ρ ↪ Z1 (transportAction f e ρ) where
  toFun c := ⟨fun h => e (c.val (f.symm h)), fun x y => by
    change e (c.val (f.symm (x*y))) =
      e (c.val (f.symm x)) * e (ρ (f.symm x) (e.symm (e (c.val (f.symm y)))))
    rw [map_mul,c.property,map_mul,MulEquiv.symm_apply_apply]⟩
  inj' a b h := by
    apply Subtype.ext
    funext g
    have he : e (a.val (f.symm (f g))) = e (b.val (f.symm (f g))) :=
      congrFun (congrArg Subtype.val h) (f g)
    simpa using e.injective he

end Z1

theorem small_coefficient (A : Type v) [Group A] [Finite A] :
    ∃ (B : Type) (_ : Group B) (_ : Finite B), Nonempty (A ≃* B) := by
  have lift (B : Type) (i : B ≃ A) : ∃ _ : Group B, Nonempty (A ≃* B) := by
    let _ := i.group
    exact ⟨inferInstance,⟨i.mulEquiv.symm⟩⟩
  obtain ⟨g,j⟩ := lift _ (Finite.equivFin A).symm
  exact ⟨_,g,inferInstance,j⟩

theorem cocycle_estimate_universe {C : ℝ} (h : CocycleEstimate.{0,0} C) :
    CocycleEstimate.{u,v} C := by
  intro L _ _ _ A _ _ ρ
  let f : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let M := f.fieldRange
  let e : L ≃ₐ[ℚ] M := f.equivFieldRange
  have : Module.Finite ℚ M := Module.Finite.equiv e.toLinearEquiv
  have : NumberField M := NumberField.of_module_finite ℚ M
  have : IsGalois ℚ M := IsGalois.of_algEquiv e
  obtain ⟨B,_,_,⟨j⟩⟩ := small_coefficient A
  have t := Z1.transport e.autCongr j ρ
  refine (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ t.injective))).trans ?_
  have b := h M _ (Z1.transportAction e.autCongr j ρ)
  rw [← Nat.card_congr j.toEquiv] at b
  rw [rootLog_congr e]
  exact b

theorem CocycleEstimate.mono {C D : ℝ} (h : CocycleEstimate.{u,v} C) (e : C ≤ D) :
    CocycleEstimate.{u,v} D := by
  intro L _ _ _ A _ _ ρ
  have hp : (1:ℝ) ≤ Nat.card A := by exact_mod_cast Nat.card_pos (α := A)
  exact (h L A ρ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e
    (add_nonneg zero_le_one (rootLog_nonneg L))) (log_nonneg hp))

theorem cocycle_estimate_of_rank {C : ℝ} (h : RankEstimate.{u} C) :
    CocycleEstimate.{u,v} (C+3) := by
  intro L _ _ _ A _ _ ρ
  have hp : (1:ℝ) ≤ Nat.card A := by exact_mod_cast Nat.card_pos (α := A)
  have lo := log_le_log (Nat.cast_pos.mpr (Nat.card_pos (α := Z1 ρ)))
    (Nat.cast_le.mpr (Z1.card_le_pow_rank ρ))
  rw [Nat.cast_pow,log_pow] at lo
  exact lo.trans (mul_le_mul_of_nonneg_right (by linarith [h L,rootLog_nonneg L]) (log_nonneg hp))

end Tame
