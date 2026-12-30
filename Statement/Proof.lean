module
public import Statement.Claim
public import Harbater.AllPrimesB
public import Harbater.Corollary

/-! Connect the proofs of the paper to the independent Mathlib statements. -/
public section
open scoped Classical NumberField
namespace Statement
open Harbater
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [Field K] [NumberField K] (S : Finset (Prime K))

theorem agree : field K S = Article.extension K S := by
  obtain ⟨g, h⟩ := Article.maximal K S
  refine le_antisymm (sSup_le ?_) (le_sSup ?_)
  · intro E hE
    have : IsGalois K E := hE.1
    exact (h E).mpr hE.2
  · exact ⟨g, (h _).mp le_rfl⟩

theorem realizes : allowed K S (field K S) := by
  rw [agree]
  obtain ⟨g,h⟩ := Article.maximal K S
  exact ⟨g,(h _).mp le_rfl⟩

theorem log_product : x K S = Article.x K S := Tame.log_supportProduct S.toLeft

theorem theorem_A : TheoremA K := by
  refine ⟨Article.d K, fun s => ⟨realizes K s, ?_⟩, ?_⟩
  · rw [agree]
    exact Article.generator_minimum K s
  · simpa only [log_product] using Article.theorem_A K

theorem corollary : HarbaterConjecture := by
  obtain ⟨C,h⟩ := Article.conjecture_2_1
  refine ⟨C,?_⟩
  intro N hN hsq U hfin hinf
  have hs : U = Article.support N := by
    ext a
    cases a with
    | inl v => exact (hfin v).trans (Article.support_finite hN v).symm
    | inr v => exact iff_of_true (hinf v) (Article.support_infinite N v)
  subst U
  have lift (E : FieldInClosure ℚ) (e : E = Article.extension ℚ (Article.support N)) :
      ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
      ∀ f : Gal(E/ℚ) →* H, @Continuous _ _ (krullTopology ℚ E) _ f →
        Function.Surjective f → (Group.rank H : ℝ) ≤ Real.log N + C := by
    subst E
    exact h N hN hsq
  exact lift _ (agree _ _)

theorem theorem_B (k : Type) [Field k] [NumberField k] : TheoremB k := by
  intro U
  refine ⟨realizes k U, Article.d k U, Article.r k U, ?_⟩
  rw [agree]
  exact ⟨Article.generator_minimum k U, Article.relation_minimum k U,
    (Article.theorem_B k U).2⟩

#print axioms agree
#print axioms realizes
#print axioms log_product
#print axioms theorem_A
#print axioms corollary
#print axioms theorem_B

end Statement
