module

public import Tame.Main
public import Tame.Maximal
public import Harbater.RankThree
public import Harbater.Optimize

/-! Passage from a count of actual crossed homomorphisms to a single
generating family in the tame Krull group. The optimizations do not use
any information about the size of the field or of the finite quotient. -/

@[expose] public section
noncomputable section
namespace Harbater
open Tame Real

abbrev Support := Finset (PrimePlace ℚ)

def size (S : Support) : ℝ := log (supportProduct S)

lemma size_nonneg (S : Support) : 0 ≤ size S := log_natCast_nonneg _

def ParameterEstimate (a C : ℝ) : Prop :=
  ∀ (n : ℝ), 1 ≤ n → ∀ (S : Support) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    Admissible ℚ S L → Lifting.LogBound Gal(L/ℚ) (a/n * size S + C * exp (2*n))

def TestGeneration (S : Support) (d : ℝ) : Prop :=
  (∃ F : Finset (Gtame ℚ S), (F.card : ℝ) ≤ d ∧
    Dense (Subgroup.closure (F : Set (Gtame ℚ S)) : Set (Gtame ℚ S))) ∧
  ∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q],
    ∀ f : Gtame ℚ S →* Q, Continuous f → Function.Surjective f → (Group.rank Q : ℝ) ≤ d

lemma family_of_bound {S : Support} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Admissible ℚ S L → (Group.rank Gal(L/ℚ) : ℝ) ≤ d) :
    TestGeneration S d := by
  have H : GeneratedBy (Gtame ℚ S) ⌊d⌋₊ := by
    apply (tame_iff_composites ℚ S _).mpr
    intro s
    let A := composite ℚ S s
    let : NumberField A := NumberField.of_module_finite ℚ _
    exact Nat.le_floor (h A (composite_good ℚ S s))
  have hh {k : ℕ} (h : k ≤ ⌊d⌋₊) : (k:ℝ) ≤ d :=
    (Nat.cast_le.mpr h).trans (Nat.floor_le hd)
  obtain ⟨F,hf,hdense⟩ := H.dense_finset
  exact ⟨⟨F,hh hf,hdense⟩, fun _ _ _ _ _ f hc hs => hh (H.rank_le f hc hs)⟩

section
variable {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (cost : ParameterEstimate a C)
include ha hC cost

lemma finiteParametric (S : Support) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : Admissible ℚ S L) (n : ℝ) (hn : 1 ≤ n) :
    (Group.rank Gal(L/ℚ) : ℝ) ≤ a/n * size S + (C+3) * exp (2*n) := by
  have hn' : 0 < n := by linarith
  have hs := size_nonneg S
  have e : 1 ≤ exp (2*n) := one_le_exp_iff.mpr (by positivity)
  have r := Lifting.sharp_rank twoGenerators outerSoluble (by
    exact add_nonneg (mul_nonneg (div_nonneg ha hn'.le) hs)
      (mul_nonneg hC (exp_pos _).le)) (cost n hn S L h)
  linarith

theorem sublinear (S : Support) :
    TestGeneration S ((4*a + 8*exp 2*(C+3)) * target (size S)) := by
  have hs := size_nonneg S
  refine family_of_bound (mul_nonneg (by positivity)
    (le_trans zero_le_one (target_ge hs))) ?_
  intro L _ _ _ h
  exact optimize ha (by positivity) hs (finiteParametric ha hC cost S L h)

theorem arbitraryCoefficient {ε : ℝ} (he : 0 < ε) (S : Support) :
    TestGeneration S (ε * size S + (C+3) * exp (2 * (1+a/ε))) := by
  have hs := size_nonneg S
  refine family_of_bound (by positivity) ?_
  intro L _ _ _ h
  exact epsilon ha hs he (finiteParametric ha hC cost S L h)

theorem coefficient_one (S : Support) :
    TestGeneration S (size S + (C+3) * exp (2 * (1+a))) := by
  simpa only [one_mul,div_one] using arbitraryCoefficient ha hC cost zero_lt_one S

end

#print axioms sublinear
#print axioms coefficient_one

end Harbater
