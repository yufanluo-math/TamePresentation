module
public import Tame.ArithmeticComplete
public import Tame.RankSimple
public import Tame.AuxiliaryUniverse
public import Tame.RealSplitting
public import Tame.SupportExact
public import Tame.DenseConclusion

@[expose] public section

/-!
# Finite generation and the uniform estimate

The arithmetic estimate has no hypothesis about finite simple groups.
The remaining rank and generation statements below expose their group
theoretic input in their types. All the arithmetic inputs are instantiated.
-/
namespace Tame
universe u v

theorem uniform_auxiliary : ∃ C : ℝ, 0 ≤ C ∧ AuxiliaryEstimate.{u,v} C := by
  obtain ⟨C,hC,h⟩ := arithmetic_auxiliary
  exact ⟨C,hC,auxiliary_estimate_universe h⟩

/-- First assertion of Theorem B, before passage to conjugacy classes. -/
theorem uniform_cocycles : ∃ C : ℝ, 0 ≤ C ∧ CocycleEstimate.{u,v} C := by
  obtain ⟨C,hC,h⟩ := arithmetic_cocycles
  exact ⟨C,hC,cocycle_estimate_universe h⟩

/-- Both assertions of Theorem B with the same constant. -/
theorem theoremB_PS (ps : PaganoShusterman.{0,0}) :
    ∃ C : ℝ, 0 ≤ C ∧ CocycleEstimate.{u,v} C ∧ RankEstimate.{u} C := by
  obtain ⟨C,hC,h⟩ := arithmetic_cocycles
  exact ⟨C,hC,cocycle_estimate_universe h,
    rank_estimate_universe (rank_estimate_of_cocycle ps hC h)⟩

/-- An alternative to the crown theorem, using only two facts about finite
simple groups. The absolute constant increases by 14. -/
theorem theoremB_simple (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0}) :
    ∃ C : ℝ, 0 ≤ C ∧ CocycleEstimate.{u,v} C ∧ RankEstimate.{u} C := by
  obtain ⟨C,hC,h⟩ := arithmetic_cocycles
  exact ⟨C+14,by linarith,
    (cocycle_estimate_universe h).mono (by linarith), rank_via_simple p s hC h⟩

/-- A single constant controls the generators for all number fields and
all finite sets of finite primes. -/
theorem theoremA_bound (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K)),
      GeneratedBy (Gtame K S) ⌈rankCap K S C⌉₊ := by
  obtain ⟨C,hC,_,hr⟩ := theoremB_simple.{u,0} p s
  exact ⟨C,hC,fun K _ _ S => tame_generated_of_rank_estimate K S hC hr⟩

/-- Theorem A via the two statements about simple groups. -/
theorem theoremA_simple (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0})
    (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K)) :
    TopologicallyFG (Gtame K S) := by
  obtain ⟨C,_,hr⟩ := theoremA_bound.{u} p s
  exact ⟨_,hr K S⟩

theorem theoremA_real (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0})
    (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K))
    (R : Set (K →+* ℝ)) :
    TopologicallyFG Gal(splitField K (tameField K S) R/K) := by
  obtain ⟨d,h⟩ := theoremA_simple p s K S
  exact ⟨d,splitField_generated K (tameField K S) R h⟩

theorem bounded_tower (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0})
    (E : Type u) [Field E] [CharZero E] [IsGalois ℚ E] {B : ℝ}
    (hb : ∀ L : FiniteGaloisIntermediateField ℚ E, layerRoot E L ≤ B) :
    TopologicallyFG Gal(E/ℚ) := by
  obtain ⟨C,hC,_,hr⟩ := theoremB_simple.{u,0} p s
  exact ⟨_,tower_of_bounded_root E hC hr hb⟩

/-- On the whole tame group, count actual continuous cocycles with values
in every finite discrete coefficient group, with arbitrary continuous action. -/
theorem theoremA_cocycles :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K)),
      ContinuousEstimate.{u,v} (Gtame K S) (relativeCap K S C) := by
  obtain ⟨C,hC,h⟩ := uniform_cocycles.{u,u}
  exact ⟨C,hC,fun K _ _ S _ _ _ ρ hρ => tame_continuous_bound K S hC h ρ hρ⟩

/-- No simple-group fact is needed in the prosolvable case. -/
theorem theoremA_solvable (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K))
    (E : Type u) [Field E] [Algebra K E] [IsGalois K E]
    (f : E →ₐ[K] tameField K S)
    (hs : ∀ L : FiniteGaloisIntermediateField K E, Group.IsSolvable Gal(L/K)) :
    TopologicallyFG Gal(E/K) := by
  obtain ⟨C,hC,h⟩ := uniform_cocycles.{u,u}
  exact ⟨_,solvable_generated K S hC h E f hs⟩

/-- Uniformly over all Galois extensions whose finite layers satisfy the
ramification conditions. No embedding of the infinite field is required. -/
theorem all_towers (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K))
      (E : Type u) [Field E] [Algebra K E] [IsGalois K E], AllLayers K S E →
      ∃ F : Finset Gal(E/K), F.card ≤ ⌈17 + relativeCap K S C⌉₊ ∧
        Dense (Subgroup.closure (F : Set Gal(E/K)) : Set Gal(E/K)) := by
  obtain ⟨C,hC,h⟩ := uniform_cocycles.{u,u}
  refine ⟨C,hC,?_⟩
  intro K _ _ S E _ _ _ he
  exact (generated_of_allLayers K S E he hC h p s).dense_finset

theorem theoremA_set (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0})
    (K : Type u) [Field K] [NumberField K] (S : Set (PrimePlace K)) (hs : S.Finite) :
    ∃ F : Finset (Gtame K hs.toFinset),
      Dense (Subgroup.closure (F : Set (Gtame K hs.toFinset)) :
        Set (Gtame K hs.toFinset)) :=
  (theoremA_simple p s K hs.toFinset).dense_finset

theorem sharper_bound_PS (ps : PaganoShusterman.{0,0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K)),
      GeneratedBy (Gtame K S) ⌈3 + relativeCap K S C⌉₊ := by
  obtain ⟨C,hC,h⟩ := uniform_cocycles.{u,u}
  exact ⟨C,hC,fun K _ _ S => direct_tame_PS K S hC h ps⟩

end Tame
