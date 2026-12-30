module
public import Tame.RelativeBound

@[expose] public section

/-! Prime-by-prime factorization of the relative different, including
all unramified primes in the specified support with exponent zero. -/
noncomputable section
namespace Tame
open NumberField IsDedekindDomain Module Real
open scoped NumberField
attribute [local instance] FractionRing.liftAlgebra Ideal.Quotient.field
variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

def diffPart (v : PrimePlace K) : Ideal (𝓞 L) :=
  ∏ P ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L),
    P ^ (P.ramificationIdx (𝓞 K) - 1)

lemma over_prime (v : PrimePlace K) {P : Ideal (𝓞 L)}
    (hp : P ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L)) :
    Prime P ∧ P.LiesOver v.asIdeal := by
  have he := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot _).mp hp
  exact ⟨Ideal.prime_of_isPrime (Ideal.ne_bot_of_mem_primesOver v.ne_bot he) he.1,he.2⟩

lemma part_nonzero (v : PrimePlace K) : diffPart K L v ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun P hp =>
    pow_ne_zero _ (over_prime K L v hp).1.ne_zero

lemma part_above (v : PrimePlace K) (w : PrimePlace L) (hw : w.asIdeal.LiesOver v.asIdeal) :
    emultiplicity w.asIdeal (diffPart K L v) = ↑(w.asIdeal.ramificationIdx (𝓞 K) - 1) := by
  classical
  have hp := Ideal.prime_of_isPrime w.ne_bot w.isPrime
  rw [diffPart, Finset.emultiplicity_prod hp, Finset.sum_eq_single_of_mem w.asIdeal
    ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot _).mpr ⟨w.isPrime,hw⟩)]
  · exact emultiplicity_pow_self_of_prime hp _
  intro Q hQ hne
  rw [emultiplicity_pow hp, emultiplicity_eq_zero_of_irreducible_ne hp.irreducible
    (over_prime K L v hQ).1.irreducible (Ne.symm hne),mul_zero]

lemma part_elsewhere (v u : PrimePlace K) (w : PrimePlace L) (hw : w.asIdeal.LiesOver v.asIdeal)
    (hne : u ≠ v) : emultiplicity w.asIdeal (diffPart K L u) = 0 := by
  have hp := Ideal.prime_of_isPrime w.ne_bot w.isPrime
  rw [diffPart, Finset.emultiplicity_prod hp]
  apply Finset.sum_eq_zero
  intro Q hQ
  obtain ⟨hq,ho⟩ := over_prime K L u hQ
  have hn : w.asIdeal ≠ Q := by
    rintro rfl
    exact hne (HeightOneSpectrum.ext (ho.over.trans hw.over.symm))
  rw [emultiplicity_pow hp,
    emultiplicity_eq_zero_of_irreducible_ne hp.irreducible hq.irreducible hn,mul_zero]

end Tame
