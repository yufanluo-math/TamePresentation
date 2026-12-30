module
public import Harbater.Decomp
public import Tame.SupportExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesLevel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Every tame layer embeds in a totally imaginary tame layer. Only the
prime 3 is added, independently of the ground support and of the layer. -/
@[expose] public section
noncomputable section
namespace Harbater
open Tame NumberField IsDedekindDomain
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField Pointwise IntermediateField
attribute [local instance] Ideal.Quotient.field
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def third : Nat.Primes := ⟨3, by decide⟩
def rational (p : Nat.Primes) : PrimePlace ℚ := (ratPlace p).toPrime

lemma prime_eq {K : Type} [Field K] [NumberField K] [Places K] (w : FPlace K) :
    residualPrime w.toPrime = w.p.val := by
  apply Nat.dvd_antisymm
  · exact (mem_prime_iff _ _).mp w.p_mem
  · exact (w.natCast_mem _).mp (residualPrime_mem _)

@[simp] lemma rational_prime (p : Nat.Primes) : residualPrime (rational p) = p.val :=
  prime_eq (ratPlace p)

lemma residual_inj : Function.Injective (residualPrime (K := ℚ)) := by
  intro u v
  obtain ⟨a,rfl⟩ := (FPlace.equivPrime (K := ℚ)).surjective u
  obtain ⟨b,rfl⟩ := (FPlace.equivPrime (K := ℚ)).surjective v
  change residualPrime (rational a) = residualPrime (rational b) → _
  rw [rational_prime,rational_prime]
  intro e
  exact congrArg (FPlace.equivPrime (K := ℚ)) (Subtype.ext e)

lemma over_int {E : Type*} [Field E] [NumberField E] (w : PrimePlace E) {p : ℕ}
    (hp : p.Prime) (he : residualPrime w = p) :
    w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  apply (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' (Nat.prime_iff_prime_int.mp hp)).mpr
  rw [map_natCast,← he]
  exact residualPrime_mem _

lemma inertia_int {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E] (w : PrimePlace E)
    {p : ℕ} (hp : p.Prime) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    Nat.card (w.asIdeal.inertia Gal(E/ℚ)) = w.asIdeal.ramificationIdx ℤ := by
  let q := Ideal.span {(p : ℤ)}
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hq : q.IsMaximal := ((Ideal.span_singleton_prime hprime.ne_zero).mpr
    hprime).isMaximal (Ideal.span_singleton_eq_bot.not.mpr hprime.ne_zero)
  have hG : IsGaloisGroup Gal(E/ℚ) ℤ (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ ℚ E
  rw [Ideal.card_inertia_eq_ramificationIdxIn q w.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx q w.asIdeal Gal(E/ℚ)]

lemma cyclo_ok (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    [IsCyclotomicExtension {3} ℚ E]
    (S : Finset (PrimePlace ℚ)) (hs : rational third ∈ S) : Admissible ℚ S E := by
  intro v w hv
  rw [← inertia_card v w]
  by_cases he : v = rational third
  · have h3 : residualPrime w = 3 := by
      rw [residualPrime_over v w, he, rational_prime]; rfl
    have := over_int w (by decide : Nat.Prime 3) h3
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [inertia_int w (by decide : Nat.Prime 3),
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime 3 E w.asIdeal]
    refine ⟨fun hh => (hh (he.symm ▸ hs)).elim, ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ne, Ideal.Quotient.eq_zero_iff_mem,
      mem_prime_iff, he,rational_prime]
    exact (by decide : ¬ (3:ℕ) ∣ 3 - 1)
  · have hp := residualPrime_prime v
    have hne : ¬ residualPrime v ∣ 3 := by
      intro hd
      have hh := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hd
      exact he (residual_inj (by rw [hh,rational_prime]; rfl))
    have := over_int w hp (residualPrime_over v w)
    have : Fact (Nat.Prime (residualPrime v)) := ⟨hp⟩
    rw [inertia_int w hp, IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd
      (residualPrime v) E w.asIdeal hne]
    simp

theorem imaginary_layer (S : Finset (PrimePlace ℚ)) (hs : rational third ∈ S) :
    ∃ A : TameLayer ℚ S, IsTotallyComplex A.val := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 3
  let E := ℚ⟮ζ⟯
  have c : IsCyclotomicExtension {3} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have nf : NumberField E := IsCyclotomicExtension.numberField {3} ℚ E
  have g : IsGalois ℚ E := IsCyclotomicExtension.isGalois {3} ℚ E
  let B : FiniteLayer ℚ :=
    { toIntermediateField := E
      finiteDimensional := inferInstanceAs (FiniteDimensional ℚ E)
      isGalois := g }
  exact ⟨⟨B,cyclo_ok E S hs⟩,IsCyclotomicExtension.Rat.isTotallyComplex E (n:=3) (by decide)⟩

theorem extend {S : Finset (PrimePlace ℚ)} (L : FiniteLayer ℚ) (h : GoodLayer ℚ S L) :
    ∃ E : Level, Admissible ℚ (insert (rational third) S) E ∧
       Nonempty (L →ₐ[ℚ] E) := by
  classical
  let T := insert (rational third) S
  have : NumberField L := NumberField.of_module_finite ℚ L
  obtain ⟨A,ha⟩ := imaginary_layer T (Finset.mem_insert_self ..)
  have ht : Admissible ℚ T L := by
    intro v w hv
    exact ⟨fun e => (h v w hv).1 (fun hv => e (Finset.mem_insert_of_mem hv)), (h v w hv).2⟩
  let B : TameLayer ℚ T := ⟨L,ht⟩
  let s : Finset (TameLayer ℚ T) := {A,B}
  let C := composite ℚ T s
  let e : A.val →ₐ[ℚ] C := IntermediateField.inclusion
    (composite_contains ℚ T s (i := A) (by simp [s]))
  let _ : Algebra A.val C := e.toAlgebra
  have : NumberField C := NumberField.of_module_finite ℚ C
  have : NumberField A.val := NumberField.of_module_finite ℚ A.val
  have hc : IsTotallyComplex C := isTotallyComplex_of_algebra A.val C
  exact ⟨⟨C,hc⟩,composite_good ℚ T s,⟨IntermediateField.inclusion
    (composite_contains ℚ T s (i := B) (by simp [s]))⟩⟩

#print axioms extend
end Harbater
