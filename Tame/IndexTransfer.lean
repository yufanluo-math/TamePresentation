module
public import Tame.OuterRank
public import Tame.CocycleUniverse

@[expose] public section

/-! Transfer the cocycle estimate itself through a tower, with the
index as the only loss. No theorem on finite simple groups is used. -/
namespace Tame.Lifting
open Function Subgroup MulAction
universe u
variable {G : Type u} [Group G] {c : ℝ}

theorem LogBound.subgroup [Finite G] (h : LogBound G c) (H : Subgroup G) :
    LogBound H (c * H.index) := by
  classical
  let a : G ⧸ H := (1:G)
  have rep (i : G ⧸ H) : ∃ x : G, x • a = i ∧ (i = a → x = 1) := by
    by_cases e : i = a
    · exact ⟨1, (one_smul G a).trans e.symm, fun _ => rfl⟩
    obtain ⟨x,hx⟩ := exists_smul_eq G a i
    exact ⟨x,hx,fun hi => (e hi).elim⟩
  choose f hf h1 using rep
  let t : Transversal G (G ⧸ H) := ⟨a,f,h1 _ rfl,hf⟩
  have e : t.stab = H := stabilizer_quotient H
  have g := t.subgroup_bound h
  rw [e] at g
  exact g

theorem LogBound.restrict [Finite G] (h : LogBound G c)
    {J : Type u} [Group J] (f : J →* G) (hf : Injective f) :
    LogBound J (c * f.range.index) := by
  let e := MonoidHom.ofInjective hf
  exact (h.subgroup f.range).quotient e.symm.toMonoidHom e.symm.surjective

end Tame.Lifting

namespace Tame
open Module Lifting
universe u

theorem restrict_cocycles (K L : Type u) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [IsGalois ℚ L] {c : ℝ} (h : LogBound Gal(L/ℚ) c) :
    LogBound Gal(L/K) (c * finrank ℚ K) := by
  have hgal := IsGalois.tower_top_of_isGalois ℚ K L
  let f : Gal(L/K) →* Gal(L/ℚ) := AlgEquiv.restrictScalarsHom ℚ
  have hf : Function.Injective f := AlgEquiv.restrictScalarsHom_injective ℚ
  let e : Gal(L/K) ≃* f.range := MonoidHom.ofInjective hf
  have hi : f.range.index = finrank ℚ K := by
    have h' := f.range.index_mul_card
    rw [← Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank,
      IsGalois.card_aut_eq_finrank, ← finrank_mul_finrank ℚ K L] at h'
    exact Nat.mul_right_cancel finrank_pos h'
  rw [← hi]
  exact h.restrict f hf

theorem tower_cocycles (K E L : Type u) [Field K] [Field E] [Field L]
    [NumberField K] [NumberField E] [NumberField L] [Algebra K E] [Algebra E L]
    [IsGalois K E] [IsGalois ℚ L] {c : ℝ} (h : LogBound Gal(L/ℚ) c) :
    LogBound Gal(E/K) (c * finrank ℚ K) := by
  let _ : Algebra K L := ((algebraMap E L).comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hgal := IsGalois.tower_top_of_isGalois ℚ K L
  exact (restrict_cocycles K L h).quotient (AlgEquiv.restrictNormalHom E)
    (AlgEquiv.restrictNormalHom_surjective L)

end Tame
