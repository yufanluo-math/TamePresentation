module
public import Tame.SectionOne

@[expose] public section

/-! The two immediate applications of the uniform estimate to towers and quotients. -/
namespace Tame
open Function
universe u

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] [IsTopologicalGroup H]

theorem GeneratedBy.quotient {d : ℕ} (h : GeneratedBy G d)
    (p : G →* H) (hc : Continuous p) (hs : Surjective p) : GeneratedBy H d := by
  obtain ⟨t,ht⟩ := h
  refine ⟨p ∘ t,?_⟩
  rw [Set.range_comp,← MonoidHom.map_closure]
  exact DenseRange.topologicalClosure_map_subgroup (f := p) hc hs.denseRange ht

theorem TopologicallyFG.quotient (h : TopologicallyFG G)
    (p : G →* H) (hc : Continuous p) (hs : Surjective p) : TopologicallyFG H := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,hd.quotient p hc hs⟩

variable (E : Type u) [Field E] [CharZero E] [IsGalois ℚ E]

noncomputable def layerRoot (L : FiniteGaloisIntermediateField ℚ E) : ℝ :=
  letI : NumberField L := NumberField.of_module_finite ℚ L
  rootLog L

theorem tower_of_bounded_root {C B : ℝ} (hc : 0 ≤ C) (h : RankEstimate.{u} C)
    (hb : ∀ L : FiniteGaloisIntermediateField ℚ E, layerRoot E L ≤ B) :
    GeneratedBy Gal(E/ℚ) ⌈3 + C * (1+B)⌉₊ := by
  apply (galois_generatedBy_iff _).mpr
  intro L
  have : NumberField L := NumberField.of_module_finite ℚ L
  have le : rootLog L ≤ B := hb L
  apply (Nat.cast_le (α := ℝ)).mp
  refine (h L).trans (le_trans ?_ (Nat.le_ceil _))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl le) hc)

end Tame
