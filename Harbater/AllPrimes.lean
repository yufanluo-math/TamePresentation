module
public import Harbater.CountStatement
public import Harbater.SchreierEstimate
public import Mathlib.Data.Finset.Sum

@[expose] public noncomputable section
namespace Harbater.Article
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Tame NumberField IsDedekindDomain Real Filter
open scoped NumberField

variable (K : Type*) [Field K] [NumberField K]
abbrev Prime := PrimePlace K ⊕ InfinitePlace K
variable (S : Finset (Prime K))
abbrev extension := tameField K S.toLeft
abbrev group := Gal(extension K S/K)
abbrev d := generatorNumber K S.toLeft
def x := ∑ p ∈ rationalSupport S.toLeft, log p

/-- Adding or deleting any archimedean places leaves the extension unchanged. -/
lemma archimedean (U : Finset (InfinitePlace K)) :
    extension K (S.toLeft.disjSum U) = extension K S := by
  simp only [extension,Finset.toLeft_disjSum]

/-- This characterization uses residue characteristic and ramification
indices of prime ideals.  There is no condition on an infinite prime. -/
theorem maximal :
    IsGalois K (extension K S) ∧
    ∀ (E : IntermediateField K (AlgebraicClosure K)) [IsGalois K E],
      E ≤ extension K S ↔ ∀ L : FiniteGaloisIntermediateField K E,
        letI : NumberField L := NumberField.of_module_finite K L
        ∀ v : HeightOneSpectrum (𝓞 K), ∀ w : HeightOneSpectrum (𝓞 L),
          w.asIdeal.LiesOver v.asIdeal →
          (Sum.inl v ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1) ∧
          ¬ ringChar ((𝓞 K) ⧸ v.asIdeal) ∣ w.asIdeal.ramificationIdx (𝓞 K) := by
  refine ⟨inferInstance,fun E _ => ?_⟩
  simpa only [AllLayers,Admissible,Finset.mem_toLeft,ne_eq,ringChar.spec]
    using maximal_tame K S.toLeft E

/-- The minimum is computed in the full group for the Krull topology. -/
lemma generator_minimum :
    IsLeast {m : ℕ | ∃ a : Fin m → group K S,
       @closure (group K S) (krullTopology K (extension K S))
        (Subgroup.closure (Set.range a) : Set (group K S)) = Set.univ} (d K S) := by
  constructor
  · obtain ⟨a,ha⟩ := generatorNumber_spec K S.toLeft
    exact ⟨a,by rw [← Subgroup.topologicalClosure_coe,ha,Subgroup.coe_top]⟩
  · rintro m ⟨a,ha⟩
    apply generatorNumber_min K S.toLeft
    refine ⟨a,SetLike.coe_injective ?_⟩
    rw [Subgroup.topologicalClosure_coe,ha,Subgroup.coe_top]

private lemma mass_eq : x K S = logSupport K S.toLeft :=
  (log_supportProduct S.toLeft).symm

theorem theorem_A :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset (Prime K),
      (d K S : ℝ) ≤ C * (1 + x K S / log (2 + x K S))) ∧
    (∃ S : ℕ → Finset (Prime K), Tendsto (fun n => x K (S n)) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (1-ε)*x K (S n) / log (x K (S n)) ≤ d K (S n)) := by
  obtain ⟨⟨C,hc,h⟩,s,t,b⟩ := Harbater.theorem_A K
  refine ⟨⟨C,hc,fun U => ?_⟩,fun i => (s i).disjSum ∅,?_⟩
  · rw [mass_eq]; exact h U.toLeft
  · simpa only [mass_eq,d,Finset.toLeft_disjSum] using And.intro t b

#print axioms maximal
#print axioms generator_minimum
#print axioms theorem_A

end Harbater.Article
