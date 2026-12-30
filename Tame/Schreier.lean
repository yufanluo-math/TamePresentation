module
public import Tame.Compositum
public import TauCeti.GroupTheory.Schreier

@[expose] public section

/-! The exact finite index and the sharp Schreier estimate. -/
open Module

namespace Tame

section
variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois ℚ L]

theorem rank_restrictScalars :
    Group.rank Gal(L/K) ≤ 1 + finrank ℚ K * (Group.rank Gal(L/ℚ) - 1) := by
  have hgal := IsGalois.tower_top_of_isGalois ℚ K L
  let f : Gal(L/K) →* Gal(L/ℚ) := AlgEquiv.restrictScalarsHom ℚ
  have hf : Function.Injective f := AlgEquiv.restrictScalarsHom_injective ℚ
  let e : Gal(L/K) ≃* f.range := MonoidHom.ofInjective hf
  have hi : f.range.index = finrank ℚ K := by
    have h := f.range.index_mul_card
    rw [← Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank,
      IsGalois.card_aut_eq_finrank, ← finrank_mul_finrank ℚ K L] at h
    exact Nat.mul_right_cancel finrank_pos h
  rw [Group.rank_congr e, ← hi]
  exact Subgroup.rank_le_one_add_index_mul_rank_sub_one

end

theorem rank_schreier_tower (K E L : Type*) [Field K] [Field E] [Field L]
    [NumberField K] [NumberField E] [NumberField L] [Algebra K E] [Algebra E L]
    [IsGalois K E] [IsGalois ℚ L] :
    Group.rank Gal(E/K) ≤ 1 + finrank ℚ K * (Group.rank Gal(L/ℚ) - 1) := by
  let _ : Algebra K L := ((algebraMap E L).comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hgal := IsGalois.tower_top_of_isGalois ℚ K L
  exact (rank_le_of_embedding (IsScalarTower.toAlgHom K E L)).trans (rank_restrictScalars K L)

end Tame
