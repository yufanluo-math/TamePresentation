module
public import Tame.DifferentFactors

@[expose] public section

/-! Global factorization, obtained by comparing the exponent at every
height-one prime, including those lying outside the given support. -/
noncomputable section
namespace Tame
open NumberField IsDedekindDomain Module Real
open scoped NumberField
attribute [local instance] FractionRing.liftAlgebra Ideal.Quotient.field
variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

theorem different_product (S : Finset (PrimePlace K)) (ht : Admissible K S L) :
    differentIdeal (𝓞 K) (𝓞 L) = ∏ v ∈ S, diffPart K L v := by
  classical
  have hn : differentIdeal (𝓞 K) (𝓞 L) ≠ 0 := differentIdeal_ne_bot
  have hn' : ∏ v ∈ S, diffPart K L v ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun v _ => part_nonzero K L v)
  have he (P : Ideal (𝓞 L)) (hp : Prime P) :
      emultiplicity P (differentIdeal (𝓞 K) (𝓞 L)) =
        emultiplicity P (∏ v ∈ S, diffPart K L v) := by
    let w : PrimePlace L := ⟨P,Ideal.isPrime_of_prime hp,hp.ne_zero⟩
    let v : PrimePlace K := HeightOneSpectrum.under (𝓞 K) w
    have hw : w.asIdeal.LiesOver v.asIdeal := Ideal.over_under _
    obtain ⟨hu,htame⟩ := ht v w hw
    rw [(FiniteMultiplicity.of_prime_left hp hn).emultiplicity_eq_multiplicity,
      Finset.emultiplicity_prod hp]
    change ↑(multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 L))) =
      ∑ u ∈ S, emultiplicity w.asIdeal (diffPart K L u)
    rw [tame_local_different K L v w htame]
    by_cases h : v ∈ S
    · rw [Finset.sum_eq_single_of_mem v h (fun u _ => part_elsewhere K L v u w hw),
        part_above K L v w hw]
    · rw [hu h, Nat.sub_self, Nat.cast_zero, Finset.sum_eq_zero]
      intro u hu'
      exact part_elsewhere K L v u w hw (fun e => h (e ▸ hu'))
  apply le_antisymm
  · exact Ideal.dvd_iff_le.mp
      ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hn').mpr (fun P hp => (he P hp).ge))
  · exact Ideal.dvd_iff_le.mp
      ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hn).mpr (fun P hp => (he P hp).le))

end Tame
