module
public import Tame.Inertia
public import Tame.AuxiliaryPrime
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! Cyclicity of decomposition groups at the auxiliary prime. -/

open NumberField MulAction
open scoped NumberField Pointwise
attribute [local instance] Ideal.Quotient.field

namespace Tame

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
  {p : ℕ}

theorem cyclic_decomposition (hp : p.Prime)
    (hu : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}))
    (P : Ideal (𝓞 L)) [P.IsMaximal] [hov : P.LiesOver (Ideal.span {(p : ℤ)})] :
    IsCyclic (stabilizer Gal(L/ℚ) P) := by
  let q := Ideal.span {(p : ℤ)}
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hq : q.IsMaximal := ((Ideal.span_singleton_prime hprime.ne_zero).mpr
    hprime).isMaximal (Ideal.span_singleton_eq_bot.not.mpr hprime.ne_zero)
  have hG : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  have hi : P.inertia Gal(L/ℚ) = ⊥ := by
    apply Subgroup.card_eq_one.mp
    rw [Ideal.card_inertia_eq_ramificationIdxIn q P,
      Ideal.ramificationIdxIn_eq_ramificationIdx q P Gal(L/ℚ)]
    exact hu.ramificationIdx_eq_one hov
  apply isCyclic_of_injective (Ideal.Quotient.stabilizerHom P q Gal(L/ℚ))
  rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom]
  apply bot_unique
  intro σ hσ
  have hmem : σ.val ∈ P.inertia Gal(L/ℚ) := hσ
  rw [hi, Subgroup.mem_bot] at hmem
  exact Subtype.ext hmem

end Tame
