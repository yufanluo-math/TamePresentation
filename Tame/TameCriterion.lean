module
public import Tame.Inertia
public import Tame.RationalSupport

@[expose] public section

/-!
An automorphism test for tame ramification with fixed support. The test
is preserved by restriction to normal subextensions and only depends on
the underlying permutation of the top field.
-/

open NumberField IsDedekindDomain
open scoped NumberField
attribute [local instance] Ideal.Quotient.field

namespace Tame

variable {K M E L : Type*} [Field K] [Field M] [Field E] [Field L]

def InertiaTest [Algebra K L] (N : ℕ) (P : PrimePlace L) (σ : Gal(L/K)) : Prop :=
  σ ∈ P.asIdeal.inertia Gal(L/K) ∧
  ((N : 𝓞 L) ∉ P.asIdeal ∨ σ ^ residualPrime P = 1)

section Criteria
variable [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L] {N : ℕ}

theorem kill_inertia (ht : TameOver K L N) {P : PrimePlace L} {σ : Gal(L/K)}
    (h : InertiaTest N P σ) : σ = 1 := by
  let v := HeightOneSpectrum.under (𝓞 K) P
  have hw : P.asIdeal.LiesOver v.asIdeal := Ideal.over_under _
  obtain ⟨htame,hv⟩ := ht v P hw
  rcases h.2 with hn | hp
  · have he := hv.resolve_right (mt (mem_prime_over v P N).mp hn)
    have hx := inertia_pow v P h.1
    rwa [he,pow_one] at hx
  · refine inertia_prime_trivial v P h.1 htame (residualPrime_prime P) ?_ hp
    exact (mem_prime_over v P _).mpr (residualPrime_mem P)

theorem tameOver_of_kill
    (h : ∀ (P : PrimePlace L) (σ : Gal(L/K)), InertiaTest N P σ → σ = 1) :
    TameOver K L N := by
  intro v P hP
  let I := P.asIdeal.inertia Gal(L/K)
  have hc : Nat.card I = P.asIdeal.ramificationIdx (𝓞 K) := inertia_card v P
  constructor
  · intro hz
    have hd : residualPrime P ∣ Nat.card I := by
      rw [hc,residualPrime_over v P]
      exact (ringChar.spec _ _).mp hz
    have hp : Fact (residualPrime P).Prime := ⟨residualPrime_prime P⟩
    obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := I) (residualPrime P) hd
    have he : g ^ residualPrime P = 1 := hg ▸ pow_orderOf_eq_one g
    have h1 : g = 1 := Subtype.ext (h P g.val
      ⟨g.property, Or.inr (congrArg (fun x : I => x.val) he)⟩)
    have := orderOf_eq_one_iff.mpr h1
    exact (residualPrime_prime P).ne_one (hg.symm.trans this)
  · by_cases hm : (N : 𝓞 K) ∈ v.asIdeal
    · exact Or.inr hm
    · have hn := mt (mem_prime_over v P N).mpr hm
      left
      rw [← hc, Nat.card_eq_one_iff_exists]
      exact ⟨1, fun x => Subtype.ext (h P x.val ⟨x.property,Or.inl hn⟩)⟩

theorem tameOver_iff_kill : TameOver K L N ↔
    ∀ (P : PrimePlace L) (σ : Gal(L/K)), InertiaTest N P σ → σ = 1 :=
  ⟨fun ht _ _ => kill_inertia ht, tameOver_of_kill⟩

end Criteria

theorem InertiaTest.restrict [Algebra K E] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] [IsGalois K E] [NumberField E] [NumberField L] {N : ℕ}
    {P : PrimePlace L} {σ : Gal(L/K)} (h : InertiaTest N P σ) :
    InertiaTest N (HeightOneSpectrum.under (𝓞 E) P) (σ.restrictNormal E) := by
  let w := HeightOneSpectrum.under (𝓞 E) P
  have hw : P.asIdeal.LiesOver w.asIdeal := Ideal.over_under _
  refine ⟨restrict_inertia P h.1, ?_⟩
  rcases h.2 with hn | hp
  · exact Or.inl (mt (mem_prime_over w P N).mp hn)
  · right
    change (AlgEquiv.restrictNormalHom E σ) ^ residualPrime w = 1
    rw [← residualPrime_over w P, ← map_pow, hp, map_one]

theorem InertiaTest.change_base [Algebra K L] [Algebra M L] {N : ℕ}
    {P : PrimePlace L} {σ : Gal(L/K)} {τ : Gal(L/M)}
    (h : InertiaTest N P σ) (hστ : ∀ x, σ x = τ x) : InertiaTest N P τ := by
  constructor
  · rw [Ideal.mem_inertia]
    intro x
    have he : τ • x = σ • x := RingOfIntegers.ext (hστ (x : L)).symm
    rw [he]
    exact (Ideal.mem_inertia.mp h.1) x
  · refine h.2.imp_right ?_
    intro hp
    have he (n : ℕ) (x : L) : (τ ^ n) x = (σ ^ n) x := by
      induction n with
      | zero => rw [pow_zero,pow_zero]; rfl
      | succ n ih =>
        rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,ih,hστ]
    ext x
    rw [he, hp]
    rfl

end Tame
