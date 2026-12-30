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

/-!
# Finite presentation of tame Galois groups with restricted ramification

The three results below correspond to Theorem A, Corollary 1.2 (Harbater's
conjecture) and Theorem B of Yufan Luo, *Finite presentation of tame Galois
groups with restricted ramification*, https://hexagonmath.org/2612.11387v1.

Write G for the Galois group over K of the compositum of all Galois
extensions unramified outside S and at most tamely ramified at the finite
primes in S. Equip G with the Krull topology. The results bound the number
of topological generators, give the bound log N + C with an absolute C
for finite quotients over the rationals, and bound the number of relations.

In the paper S contains every archimedean place. The definitions of the
extension and its size parameter use only the finite primes. In the two
number-field theorems we allow arbitrary archimedean entries in S, which
has the same effect as adjoining every archimedean place. The corollary
writes out the entire support over the rationals. All logarithms are natural.

This independent statement imports only Mathlib. Its definitions reproduce
those in Statement.Claim. Comparator checks the three theorem declarations
against the proofs in TameSolution.
-/
@[expose] public noncomputable section
namespace Statement
open scoped Classical NumberField
open IsDedekindDomain NumberField NumberField.InfinitePlace
open Real Filter ProfiniteGrp.ProfiniteCompletion
set_option maxHeartbeats 1500000

variable (K : Type*) [Field K] [NumberField K]

/-- A place of K, represented by a nonzero prime of its ring of integers
or by an archimedean place. -/
abbrev Prime := HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K

/-- An intermediate field between K and a fixed algebraic closure of K. -/
abbrev FieldInClosure := IntermediateField K (AlgebraicClosure K)

/-- A Galois extension E of K with the following property at every finite
Galois intermediate field L. At every prime w of L above v, the ramification
index is one outside S and is prime to the residue characteristic everywhere.
Since the residue fields are finite, this expresses tame ramification.
Archimedean places impose no condition. -/
def allowed (S : Finset (Prime K)) (E : FieldInClosure K) : Prop :=
  IsGalois K E ∧
  ∀ L : FiniteGaloisIntermediateField K E,
    letI : NumberField L := NumberField.of_module_finite K L
    ∀ v : HeightOneSpectrum (𝓞 K), ∀ w : HeightOneSpectrum (𝓞 L),
      w.asIdeal.LiesOver v.asIdeal →
      (Sum.inl v ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1) ∧
      ¬ ringChar ((𝓞 K) ⧸ v.asIdeal) ∣ w.asIdeal.ramificationIdx (𝓞 K)

/-- The compositum, in the fixed algebraic closure, of all allowed Galois
extensions, including infinite ones. Theorems A and B assert that the
compositum is itself allowed, so it is the maximal such extension. -/
def field (S : Finset (Prime K)) : FieldInClosure K :=
  sSup {E | allowed K S E}

/-- The set of distinct rational primes lying below the finite primes of S,
computed as their residue characteristics. -/
def rationalPrimes (S : Finset (Prime K)) : Finset ℕ :=
  S.toLeft.image fun v => ringChar ((𝓞 K) ⧸ v.asIdeal)

/-- The natural logarithm of the product of those distinct rational primes.
For empty finite support the product is one and its logarithm is zero. -/
def x (S : Finset (Prime K)) : ℝ :=
  Real.log ((∏ p ∈ rationalPrimes K S, p) : ℕ)

/-- The integer d is the least size of a tuple of automorphisms of E over K
whose generated subgroup is dense for the Krull topology. -/
def minimum (E : FieldInClosure K) (d : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ g : Fin m → Gal(E/K),
    @closure (Gal(E/K)) (krullTopology K E)
      (Subgroup.closure (Set.range g) : Set (Gal(E/K))) = Set.univ} d

/-- For each finite support, the maximal extension is allowed and d gives
the least number of topological generators. One nonnegative constant
depending only on K bounds d by C times (1 + x / log (2 + x)). Enlarging C
by one gives a positive constant. The formal result additionally gives a
sequence with x tending to infinity on which d is eventually at least
(1 − ε) x / log x for every fixed ε > 0. -/
def TheoremA : Prop :=
  ∃ d : Finset (Prime K) → ℕ,
    (∀ S, allowed K S (field K S) ∧ minimum K (field K S) (d S)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ S, (d S : ℝ) ≤ C * (1 + x K S / log (2 + x K S))) ∧
    (∃ S : ℕ → Finset (Prime K), Tendsto (fun n => x K (S n)) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (1-ε)*x K (S n) / log (x K (S n)) ≤ d (S n))

/-- One real constant C works for every squarefree N ≥ 1, the set S of
all places over prime divisors of N together with infinity, and every
finite discrete quotient H of G over the rationals. The least number of
generators of H is at most log N + C. -/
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

/-- A presentation on d generators with r relators. The free profinite
group is the profinite completion of the free group on d letters. A
continuous surjective homomorphism to the Galois group has kernel equal
to the closure of the normal subgroup generated by an r-tuple. -/
def relations (E : FieldInClosure k) (d r : ℕ) : Prop :=
  ∃ ρ : completion (GrpCat.of (FreeGroup (Fin d))) →* Gal(E/k),
    @Continuous _ _ _ (krullTopology k E) ρ ∧ Function.Surjective ρ ∧
    ∃ a : Fin r → completion (GrpCat.of (FreeGroup (Fin d))),
      (Subgroup.normalClosure (Set.range a)).topologicalClosure = ρ.ker

/-- For every finite S, the maximal extension is allowed and the group
has a finite profinite presentation. First minimize the number d of
generators, then the number r of relations with d generators. The integer
r − d lies between zero and the number of archimedean places, with the
upper bound reduced by one if K has a real place or at least two distinct
rational primes occur below the finite support. -/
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
end

public section

namespace TameSubmission

/-- Theorem A. Uniform topological generation over a fixed number field,
together with the lower bound along a sequence described in Statement.TheoremA. -/
theorem theorem_A (K : Type*) [Field K] [NumberField K] : Statement.TheoremA K :=
  by sorry

/-- Corollary 1.2. Harbater’s conjecture for finite continuous quotients
over the rationals with prescribed tame ramification. -/
theorem corollary : Statement.HarbaterConjecture :=
  by sorry

/-- Theorem B. Finite profinite presentation and the two bounds on the
difference between the minimum numbers of relations and generators. -/
theorem theorem_B (k : Type) [Field k] [NumberField k] : Statement.TheoremB k :=
  by sorry

end TameSubmission
