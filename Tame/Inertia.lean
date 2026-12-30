module
public import Tame.TameField
public import Mathlib.GroupTheory.Sylow
public import Mathlib.NumberTheory.RamificationInertia.HilbertTheory

@[expose] public section

/-! Finite inertia acts trivially after restriction to an unramified
subextension. An element of residue-characteristic order acts trivially
on a tamely ramified subextension. -/

open NumberField IsDedekindDomain
open scoped NumberField
attribute [local instance] Ideal.Quotient.field

namespace Tame

variable {K E L : Type*} [Field K] [Field E] [Field L]
  [NumberField K] [NumberField E] [NumberField L]

section Cardinality
variable [Algebra K E] [IsGalois K E]

theorem inertia_card (v : PrimePlace K) (w : PrimePlace E)
    [w.asIdeal.LiesOver v.asIdeal] :
    Nat.card (w.asIdeal.inertia Gal(E/K)) = w.asIdeal.ramificationIdx (𝓞 K) := by
  have hG : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K E
  rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(E/K)]

theorem inertia_pow (v : PrimePlace K) (w : PrimePlace E)
    [w.asIdeal.LiesOver v.asIdeal] {σ : Gal(E/K)} (hσ : σ ∈ w.asIdeal.inertia Gal(E/K)) :
    σ ^ w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  rw [← inertia_card v w]
  exact congrArg (fun x : w.asIdeal.inertia Gal(E/K) => x.val)
    (pow_card_eq_one' (x := (⟨σ,hσ⟩ : w.asIdeal.inertia Gal(E/K))))

end Cardinality

section Restriction
variable [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L] [IsGalois K E]

omit [NumberField K] [NumberField E] [NumberField L] in
theorem restrict_inertia (P : PrimePlace L)
    {σ : Gal(L/K)} (h : σ ∈ P.asIdeal.inertia Gal(L/K)) :
    σ.restrictNormal E ∈ (P.asIdeal.under (𝓞 E)).inertia Gal(E/K) := by
  rw [Ideal.mem_inertia] at h ⊢
  intro x
  rw [Ideal.mem_under, map_sub]
  have he : algebraMap (𝓞 E) (𝓞 L) (σ.restrictNormal E • x) =
      σ • (algebraMap (𝓞 E) (𝓞 L) x) := by
    apply NumberField.RingOfIntegers.ext
    exact AlgEquiv.restrictNormal_commutes σ E (x : E)
  rw [he]
  exact h _

end Restriction

/-- Elementary observation avoiding an explicit Sylow decomposition. -/
theorem trivial_of_prime_power_and_coprime {G : Type*} [Group G] {g : G} {p e : ℕ}
    (hp : p.Prime) (hn : ¬p ∣ e) (hgp : g ^ p = 1) (hge : g ^ e = 1) : g = 1 := by
  have hc : Nat.Coprime p e := hp.coprime_iff_not_dvd.mpr hn
  have he := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hgp) (orderOf_dvd_of_pow_eq_one hge)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ he))

theorem inertia_prime_trivial [Algebra K E] [IsGalois K E]
    (v : PrimePlace K) (w : PrimePlace E) [w.asIdeal.LiesOver v.asIdeal]
    {σ : Gal(E/K)} (hi : σ ∈ w.asIdeal.inertia Gal(E/K))
    (ht : ((w.asIdeal.ramificationIdx (𝓞 K) : ℕ) : (𝓞 K) ⧸ v.asIdeal) ≠ 0)
    {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 K) ∈ v.asIdeal) (hσ : σ ^ p = 1) :
    σ = 1 := by
  refine trivial_of_prime_power_and_coprime hp ?_ hσ (inertia_pow v w hi)
  rintro ⟨a,ha⟩
  have hz : (p : (𝓞 K) ⧸ v.asIdeal) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hv)
  exact ht (by rw [ha, Nat.cast_mul, hz, zero_mul])

end Tame
