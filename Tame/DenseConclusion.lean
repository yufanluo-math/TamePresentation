module
public import Tame.DirectTame

@[expose] public section

/-! A formulation with an ordinary finite generating set and density in
the Krull topology. The uniform statement applies to every Galois extension
whose finite Galois layers have the specified ramification. -/
namespace Tame
universe u

theorem GeneratedBy.dense_finset {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (h : GeneratedBy G d) :
    ∃ F : Finset G, F.card ≤ d ∧ Dense (Subgroup.closure (F : Set G) : Set G) := by
  classical
  obtain ⟨g,hg⟩ := h
  refine ⟨Finset.univ.image g, Finset.card_image_le.trans (by simp), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, dense_iff_closure_eq,
    ← Subgroup.topologicalClosure_coe, hg, Subgroup.coe_top]

theorem TopologicallyFG.dense_finset {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (h : TopologicallyFG G) :
    ∃ F : Finset G, Dense (Subgroup.closure (F : Set G) : Set G) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨F,_,hF⟩ := h.dense_finset
  exact ⟨F,hF⟩

variable (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K))
    (E : Type u) [Field E] [Algebra K E] [IsGalois K E]

def AllLayers : Prop :=
  ∀ L : FiniteGaloisIntermediateField K E,
    letI : NumberField L := NumberField.of_module_finite K _
    Admissible K S L

omit [IsGalois K E] in
theorem allLayers_of_embedding (f : E →ₐ[K] tameField K S) :
    AllLayers K S E := by
  intro L
  have : NumberField L := NumberField.of_module_finite K _
  exact admissible_of_embedding K S (f.comp L.toIntermediateField.val)

theorem generated_of_allLayers (hs : AllLayers K S E)
    {C : ℝ} (hc : 0 ≤ C) (h : CocycleEstimate.{u,u} C)
    (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0}) :
    GeneratedBy Gal(E/K) ⌈17 + relativeCap K S C⌉₊ := by
  apply (galois_generatedBy_iff _).mpr
  intro L
  have : NumberField L := NumberField.of_module_finite K _
  have hl := relative_cocycles K S hc h L (hs L)
  exact (Nat.cast_le (α := ℝ)).mp
    ((hl.rank_small (relativeCap_nonneg K S hc) p s).trans (Nat.le_ceil _))

end Tame
