module
public import Tame.DenseConclusion

@[expose] public section

/-! Intrinsic characterization of the maximal field. Every embedding of a
Galois extension satisfying the finite-layer conditions has image in the
given compositum, for the original set of prime ideals. -/
namespace Tame
open FiniteGaloisIntermediateField
universe u
variable (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K))
  (E : Type u) [Field E] [Algebra K E] [IsGalois K E]

theorem AllLayers.range_le (h : AllLayers K S E) (f : E →ₐ[K] AlgebraicClosure K) :
    f.fieldRange ≤ tameField K S := by
  rintro _ ⟨x,rfl⟩
  let L := adjoin K ({x} : Set E)
  have hx : x ∈ L.toIntermediateField := subset_adjoin K _ (Set.mem_singleton _)
  have : NumberField L := NumberField.of_module_finite K _
  let φ := f.comp L.toIntermediateField.val
  let M := φ.fieldRange
  let e : L ≃ₐ[K] M := φ.equivFieldRange
  have : Module.Finite K M := Module.Finite.equiv e.toLinearEquiv
  have : IsGalois K M := IsGalois.of_algEquiv e
  let N : FiniteLayer K :=
    { toIntermediateField := M
      finiteDimensional := inferInstanceAs (Module.Finite K M)
      isGalois := inferInstanceAs (IsGalois K M) }
  have ht : GoodLayer K S N := by
    have : NumberField M := NumberField.of_module_finite K _
    have he : Admissible K S L := h L
    exact he.subextension e.symm.toAlgHom
  exact (goodLayer_iff K S N).mp ht (show f x ∈ M from ⟨⟨x,hx⟩,rfl⟩)

theorem allLayers_iff_embedding :
    AllLayers K S E ↔ Nonempty (E →ₐ[K] tameField K S) := by
  refine ⟨fun h => ?_,fun ⟨f⟩ => allLayers_of_embedding K S E f⟩
  let f : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have le := AllLayers.range_le K S E h f
  exact ⟨f.codRestrict (tameField K S).toSubalgebra fun x =>
    le (show f x ∈ f.fieldRange from ⟨x,rfl⟩)⟩

theorem maximal_tame (F : IntermediateField K (AlgebraicClosure K)) [IsGalois K F] :
    F ≤ tameField K S ↔ AllLayers K S F := by
  refine ⟨fun h => allLayers_of_embedding K S F (IntermediateField.inclusion h), ?_⟩
  intro h x hx
  exact AllLayers.range_le K S F h F.val (show x ∈ F.val.fieldRange from ⟨⟨x,hx⟩,rfl⟩)

theorem tameField_allLayers : AllLayers K S (tameField K S) :=
  (maximal_tame K S _).mp le_rfl

end Tame
