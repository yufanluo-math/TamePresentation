module
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Sum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Standalone statements of the paper. This file imports only Mathlib.
It contains no declarations from the proof development. -/
@[expose] public noncomputable section
namespace Statement
open scoped Classical NumberField
open IsDedekindDomain NumberField NumberField.InfinitePlace
open Real Filter ProfiniteGrp.ProfiniteCompletion
set_option maxHeartbeats 1500000

variable (K : Type*) [Field K] [NumberField K]

abbrev Prime := HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K
abbrev FieldInClosure := IntermediateField K (AlgebraicClosure K)

def allowed (S : Finset (Prime K)) (E : FieldInClosure K) : Prop :=
  IsGalois K E ∧
  ∀ L : FiniteGaloisIntermediateField K E,
    letI : NumberField L := NumberField.of_module_finite K L
    ∀ v : HeightOneSpectrum (𝓞 K), ∀ w : HeightOneSpectrum (𝓞 L),
      w.asIdeal.LiesOver v.asIdeal →
      (Sum.inl v ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1) ∧
      ¬ ringChar ((𝓞 K) ⧸ v.asIdeal) ∣ w.asIdeal.ramificationIdx (𝓞 K)

/-- Take the supremum of *all* allowed Galois extensions, including infinite ones. -/
def field (S : Finset (Prime K)) : FieldInClosure K :=
  sSup {E | allowed K S E}

def rationalPrimes (S : Finset (Prime K)) : Finset ℕ :=
  S.toLeft.image fun v => ringChar ((𝓞 K) ⧸ v.asIdeal)

def x (S : Finset (Prime K)) : ℝ :=
  Real.log ((∏ p ∈ rationalPrimes K S, p) : ℕ)

def minimum (E : FieldInClosure K) (d : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ g : Fin m → Gal(E/K),
    @closure (Gal(E/K)) (krullTopology K E)
      (Subgroup.closure (Set.range g) : Set (Gal(E/K))) = Set.univ} d

/-- The field is itself allowed, the generator minimum exists, and both
bounds hold for these same minima. -/
def TheoremA : Prop :=
  ∃ d : Finset (Prime K) → ℕ,
    (∀ S, allowed K S (field K S) ∧ minimum K (field K S) (d S)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ S, (d S : ℝ) ≤ C * (1 + x K S / log (2 + x K S))) ∧
    (∃ S : ℕ → Finset (Prime K), Tendsto (fun n => x K (S n)) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (1-ε)*x K (S n) / log (x K (S n)) ≤ d (S n))

/-- The constant precedes the integer, the set of places and the quotient. -/
def HarbaterConjecture : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → Squarefree N →
    ∀ S : Finset (Prime ℚ),
    (∀ v : HeightOneSpectrum (𝓞 ℚ),
      Sum.inl v ∈ S ↔ ringChar ((𝓞 ℚ) ⧸ v.asIdeal) ∣ N) →
    (∀ v : InfinitePlace ℚ, Sum.inr v ∈ S) →
    ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
    ∀ f : Gal(field ℚ S/ℚ) →* H,
      @Continuous _ _ (krullTopology ℚ (field ℚ S)) _ f →
      Function.Surjective f → (Group.rank H : ℝ) ≤ log N + C

variable (k : Type) [Field k] [NumberField k]

def relations (E : FieldInClosure k) (d r : ℕ) : Prop :=
  ∃ ρ : completion (GrpCat.of (FreeGroup (Fin d))) →* Gal(E/k),
    @Continuous _ _ _ (krullTopology k E) ρ ∧ Function.Surjective ρ ∧
    ∃ a : Fin r → completion (GrpCat.of (FreeGroup (Fin d))),
      (Subgroup.normalClosure (Set.range a)).topologicalClosure = ρ.ker

/-- Both minima are actual minima. Subtraction is in ℤ. -/
def TheoremB : Prop :=
  ∀ S : Finset (Prime k), allowed k S (field k S) ∧
    ∃ d r : ℕ, minimum k (field k S) d ∧
      IsLeast {m | relations k (field k S) d m} r ∧
      0 ≤ (r : ℤ) - d ∧
      (r : ℤ) - d ≤
        if 0 < nrRealPlaces k ∨ 2 ≤ (rationalPrimes k S).card then
          (nrRealPlaces k : ℤ) + nrComplexPlaces k - 1
        else (nrRealPlaces k : ℤ) + nrComplexPlaces k
end Statement
