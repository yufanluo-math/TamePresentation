module
public import Harbater.Conductor

@[expose] public noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open IntermediateField Module
open scoped IntermediateField
attribute [local instance] Ideal.Quotient.field
variable {N : ℕ} [NeZero N] {B K E : Type*} [Field B] [NumberField B] [IsGalois ℚ B]
  [Field K] [NumberField K] [Field E] [NumberField E]

variable [Algebra K E] [IsGalois K E]

def Joint (e : B →ₐ[ℚ] E) (K : Type*) [Field K] [Algebra K E] : Prop :=
  ∀ g : Gal(E/K), (∀ x, g (e x) = e x) → g = 1

variable {e : B →ₐ[ℚ] E}

omit [NeZero N] in
lemma Joint.tame (he : Joint e K) (ht : TameOver ℚ B N) : TameOver K E N := by
  apply tameOver_of_kill
  intro P g h
  apply he g
  apply fix_embedding ht e.toRingHom h
  intro x
  change g (e (algebraMap ℚ B x)) = e (algebraMap ℚ B x)
  rw [e.commutes]
  exact (g.restrictScalars ℚ).commutes x

lemma Joint.rank [IsCyclotomicExtension {N} ℚ B] (he : Joint e K) :
    Nat.card (twos (ZMod N)ˣ) ≤ finrank ℚ K * 2 ^ Group.rank Gal(E/K) := by
  let _ := e.toAlgebra
  let ρ : Gal(E/K) →* Gal(B/ℚ) :=
    (AlgEquiv.restrictNormalHom B).comp (AlgEquiv.restrictScalarsHom ℚ)
  have hρ : Function.Injective ρ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply bot_unique
    intro g hg
    have z : (g.restrictScalars ℚ).restrictNormal B = 1 := MonoidHom.mem_ker.mp hg
    apply Subgroup.mem_bot.mpr
    apply he g
    intro x
    change (g.restrictScalars ℚ) (algebraMap B E x) = algebraMap B E x
    rw [← AlgEquiv.restrictNormal_commutes _ B x,z,AlgEquiv.one_apply]
  let u : Gal(B/ℚ) ≃* (ZMod N)ˣ :=
    IsCyclotomicExtension.autEquivPow B (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))
  let f := u.toMonoidHom.comp ρ
  have hf : Function.Injective f := u.injective.comp hρ
  apply square_bound f
  rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv,← Nat.card_congr u.toEquiv,
    IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,finrank_mul_finrank]
  rw [← finrank_mul_finrank ℚ B E]
  exact Nat.le_mul_of_pos_right _ finrank_pos

#print axioms Joint.rank
#print axioms Joint.tame

def includeRoot (K : Type*) [Field K] [NumberField K] (ζ : AlgebraicClosure K) :
    ℚ⟮ζ⟯ →ₐ[ℚ] K⟮ζ⟯ :=
  inclusion (show ℚ⟮ζ⟯ ≤ (K⟮ζ⟯).restrictScalars ℚ from
    adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self K ζ)))

lemma joint_root (K : Type*) [Field K] [NumberField K] (ζ : AlgebraicClosure K)
    [NumberField ℚ⟮ζ⟯] [NumberField K⟮ζ⟯] :
    Joint (includeRoot K ζ) K := by
  intro g hg
  apply AlgEquiv.coe_toAlgHom_injective
  apply adjoin_algHom_ext
  intro x hx
  have hx' : x = ζ := hx
  subst x
  exact hg ⟨ζ,mem_adjoin_simple_self ℚ ζ⟩

#print axioms joint_root

end Harbater
