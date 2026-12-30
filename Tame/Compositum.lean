module
public import Tame.TameField
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

/-! Every finite Galois layer of the maximal tame field embeds into a
finite compositum of the defining extensions. No ramification theorem
about such a compositum is needed here. -/

open NumberField IsDedekindDomain IntermediateField
open scoped IntermediateField

namespace Tame

variable {k L M Ω : Type*} [Field k] [Field L] [Field M] [Field Ω]
    [Algebra k L] [Algebra k M] [Algebra k Ω]

theorem rank_le_of_embedding [IsGalois k L] [IsGalois k M]
    [FiniteDimensional k L] [FiniteDimensional k M] (e : L →ₐ[k] M) :
    Group.rank Gal(L/k) ≤ Group.rank Gal(M/k) := by
  let _ : Algebra L M := e.toAlgebra
  have : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  exact Group.rank_le_of_surjective _ (AlgEquiv.restrictNormalHom_surjective
    (F := k) (K₁ := L) M)

theorem finite_subfamily {ι : Type*} (F : ι → IntermediateField k Ω)
    [FiniteDimensional k L] [Algebra.IsSeparable k L]
    (e : L →ₐ[k] Ω) (he : ∀ y, e y ∈ ⨆ i, F i) :
    ∃ s : Finset ι, ∀ y, e y ∈ ⨆ i : ↥s, F i.val := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element k L
  obtain ⟨s, hs⟩ := IntermediateField.exists_finset_of_mem_iSup (he x)
  let E := ⨆ i : ↥s, F i.val
  have hxe : e x ∈ E := by
    have hle : (⨆ i ∈ s, F i) ≤ E :=
      iSup₂_le fun i hi => le_iSup (fun j : ↥s => F j.val) ⟨i, hi⟩
    exact hle hs
  have ht : (⊤ : IntermediateField k L) ≤ E.comap e := by
    rw [← hx, IntermediateField.adjoin_simple_le_iff]
    exact hxe
  exact ⟨s, fun y => ht (show y ∈ (⊤ : IntermediateField k L) from trivial)⟩

variable (K : Type*) [Field K] [NumberField K] (S : Finset (PrimePlace K))

noncomputable def composite (s : Finset (TameLayer K S)) : FiniteLayer K where
  toIntermediateField := ⨆ i : ↥s, i.val.val.toIntermediateField
  finiteDimensional := by
    have h (i : ↥s) : FiniteDimensional K i.val.val.toIntermediateField :=
      i.val.val.finiteDimensional
    exact finiteDimensional_iSup_of_finite
  isGalois := by
    have h (i : ↥s) : Normal K i.val.val.toIntermediateField := i.val.val.isGalois.to_normal
    have := normal_iSup K (AlgebraicClosure K) (fun i : ↥s => i.val.val.toIntermediateField)
    exact ⟨⟩

theorem composite_contains (s : Finset (TameLayer K S)) {i : TameLayer K S} (hi : i ∈ s) :
    i.val.toIntermediateField ≤ (composite K S s).toIntermediateField :=
  le_iSup (fun j : ↥s => j.val.val.toIntermediateField) ⟨i,hi⟩

theorem composite_le (s : Finset (TameLayer K S)) :
    (composite K S s).toIntermediateField ≤ tameField K S :=
  iSup_le fun i => layer_le K S i.val

theorem exists_composite_embedding (L : FiniteGaloisIntermediateField K (tameField K S)) :
    ∃ s : Finset (TameLayer K S), Nonempty (L →ₐ[K] composite K S s) := by
  let e : L →ₐ[K] AlgebraicClosure K := (tameField K S).val.comp L.toIntermediateField.val
  obtain ⟨s,hs⟩ := finite_subfamily (fun i : TameLayer K S => i.val.toIntermediateField)
    e (fun y => y.val.property)
  exact ⟨s, ⟨e.codRestrict (composite K S s).toIntermediateField.toSubalgebra hs⟩⟩

theorem tame_iff_composites (d : ℕ) :
    GeneratedBy (Gtame K S) d ↔
    ∀ s : Finset (TameLayer K S), Group.rank Gal(composite K S s/K) ≤ d := by
  rw [galois_generatedBy_iff]
  constructor
  · intro h s
    let E := (composite K S s).toIntermediateField
    let F := tameField K S
    have he : E ≤ F := composite_le K S s
    let L := IntermediateField.restrict he
    let i := IntermediateField.restrictAlgEquiv he
    have hf : FiniteDimensional K E := (composite K S s).finiteDimensional
    have hg : IsGalois K E := (composite K S s).isGalois
    have hl : FiniteDimensional K L := Module.Finite.equiv i.toLinearEquiv
    have hgl : IsGalois K L := IsGalois.of_algEquiv i
    exact (Group.rank_congr i.autCongr).le.trans (h ⟨L⟩)
  · intro h L
    obtain ⟨s, ⟨e⟩⟩ := exists_composite_embedding K S L
    exact (rank_le_of_embedding e).trans (h s)

end Tame
