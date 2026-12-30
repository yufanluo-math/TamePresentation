module
public import Tame.TameReduction
public import Tame.Inflation
public import Tame.CrownBound

@[expose] public section

/-! Section 1 assembled. Universes for the two arithmetic inputs are fixed
to Type 0. The conclusion applies to number fields in arbitrary universes. -/

namespace Tame
universe u

theorem rank_estimate_of_cocycle {C : ℝ} (ps : PaganoShusterman.{0,0})
    (hC : 0 ≤ C) (h : CocycleEstimate.{0,0} C) :
    RankEstimate.{0} C := by
  intro L _ _ _
  exact rank_of_cocycles (mul_nonneg hC (add_nonneg zero_le_one (rootLog_nonneg L)))
    (ps Gal(L/ℚ)) (h L)

theorem rank_estimate_universe {C : ℝ} (h : RankEstimate.{0} C) :
    RankEstimate.{u} C := by
  intro L _ _ _
  let f : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let M := f.fieldRange
  let e : L ≃ₐ[ℚ] M := f.equivFieldRange
  have : Module.Finite ℚ M := Module.Finite.equiv e.toLinearEquiv
  have : NumberField M := NumberField.of_module_finite ℚ M
  have : IsGalois ℚ M := IsGalois.of_algEquiv e
  rw [rootLog_congr e, Group.rank_congr e.autCongr]
  exact h M

theorem finite_of_auxiliary {C : ℝ} (ps : PaganoShusterman.{0,0})
    (hC : 0 ≤ C) (h : AuxiliaryEstimate.{0,0} C) :
    RankEstimate.{u} (6 * C) :=
  rank_estimate_universe (rank_estimate_of_cocycle (C := 6 * C) ps (by positivity) (cocycle_of_auxiliary hC h))

theorem tame_of_auxiliary {C : ℝ} (ps : PaganoShusterman.{0,0})
    (hC : 0 ≤ C) (h : AuxiliaryEstimate.{0,0} C)
    (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K)) :
    TopologicallyFG (Gtame K S) :=
  tame_of_rank_estimate (C := 6 * C) K S (by positivity) (finite_of_auxiliary ps hC h)

end Tame
