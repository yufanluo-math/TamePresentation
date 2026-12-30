module
public import Tame.Compactness
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.GroupTheory.Schreier

@[expose] public section

/-!
Section 1, passage from finite layers to the full Krull Galois group.
All algebraic extensions here are allowed to have infinite degree.
-/
open Function FiniteGaloisIntermediateField

namespace Tame

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]

theorem galois_generatedBy_iff (d : ℕ) :
    GeneratedBy Gal(K/k) d ↔
    ∀ L : FiniteGaloisIntermediateField k K, Group.rank Gal(L/k) ≤ d := by
  let p := fun L : FiniteGaloisIntermediateField k K =>
    AlgEquiv.restrictNormalHom (F := k) (K₁ := K) L.toIntermediateField
  have hc (L) : Continuous (p L) :=
    InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField
  have hs (L) : Surjective (p L) :=
    AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := L.toIntermediateField) K
  refine ⟨fun h L => h.rank_le (p L) (hc L) (hs L), fun h => ?_⟩
  apply generatedBy_of_finite_quotients p hc hs _ _ h
  · intro L M
    have mono {U V : FiniteGaloisIntermediateField k K} (hle : U ≤ V) :
        (p V).ker ≤ (p U).ker := by
      dsimp only [p]
      rw [IntermediateField.restrictNormalHom_ker, IntermediateField.restrictNormalHom_ker]
      exact IntermediateField.fixingSubgroup_antitone hle
    exact ⟨L ⊔ M, mono le_sup_left, mono le_sup_right⟩
  · intro σ τ hst
    ext x
    let L := adjoin k ({x} : Set K)
    have hx : x ∈ L.toIntermediateField := subset_adjoin k _ (Set.mem_singleton _)
    have he := DFunLike.congr_fun (hst L) (⟨x,hx⟩ : L)
    exact (AlgEquiv.restrictNormal_commutes σ L.toIntermediateField ⟨x,hx⟩).symm.trans
      ((congrArg (algebraMap L K) he).trans
        (AlgEquiv.restrictNormal_commutes τ L.toIntermediateField ⟨x,hx⟩))

theorem galois_fg_iff :
    TopologicallyFG Gal(K/k) ↔
    ∃ d : ℕ, ∀ L : FiniteGaloisIntermediateField k K, Group.rank Gal(L/k) ≤ d :=
  exists_congr galois_generatedBy_iff

/-- Schreier in its weaker form, sufficient for the qualitative main theorem. -/
theorem rank_of_subquotient {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q]
    (H : Subgroup G) (f : H →* Q) (hf : Surjective f) {j d : ℕ}
    (hi : H.index ≤ j) (hg : Group.rank G ≤ d) : Group.rank Q ≤ j * d :=
  (Group.rank_le_of_surjective f hf).trans
    ((Subgroup.rank_le_index_mul_rank H).trans (Nat.mul_le_mul hi hg))

end Tame
