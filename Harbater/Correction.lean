module
public import Harbater.TateKernel
public import Harbater.LocalFactor

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
open scoped LocalNorm
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 980000
variable {K : Type} [Field K] [NumberField K] [Places K]
  {T : Finset Nat.Primes} {p : Nat.Primes}
open CRep.TopDuality
variable {n : ℕ} [NeZero n] (A : CRep ℤ (GalS K T)) (r : Ref K)
  (hn : SupportedOn T n) (b : SPlace K T → Prop)
variable [Finite A] [DiscreteTopology A]

omit [DiscreteTopology A] in
lemma small_quotient (hk : KilledBy n A) (V : AddSubgroup A)
    (kill : ∀ f : epsilonKernel A r hn b, ∀ x ∈ V, f.val x = 0) :
    Nat.card (epsilonKernel A r hn b) * Nat.card V ≤ Nat.card A := by
  let g (f : epsilonKernel A r hn b) : A ⧸ V →+ muS K n hn :=
    QuotientAddGroup.lift V f.val.hom.toAddMonoidHom (fun x hx => kill f x hx)
  have hi : Injective g := by
    intro f f' e
    exact Subtype.ext (hom_ext fun x => DFunLike.congr_fun e (QuotientAddGroup.mk' V x))
  have cy : CyclicOf n (muS K n hn) := ⟨NeZero.ne _,inferInstance,muS.card ..⟩
  have k : KilledBy n (A ⧸ V) :=
    hk.of_surjective (QuotientAddGroup.mk' V) (QuotientAddGroup.mk'_surjective V)
  have : Finite (A ⧸ V →+ muS K n hn) := Finite.of_equiv _ (cy.dualEquiv k).symm.toEquiv
  have u := Nat.card_le_card_of_injective g hi
  rw [cy.card_hom k] at u
  exact (Nat.mul_le_mul_right _ u).trans_eq V.card_eq_card_quotient_mul_card_addSubgroup.symm

omit [DiscreteTopology ↑A] in
lemma epsilon_at_most (hk : KilledBy n A) :
    Nat.card (epsilonKernel A r hn b) ≤ Nat.card A := by
  have l := small_quotient A r hn b hk ⊥ (by
    intro f x hx
    rw [show x = 0 from hx]
    exact map_zero f.val.hom)
  simpa using l

omit [NeZero n] [Finite A] [DiscreteTopology A] in
lemma epsilon_trivial (v : FPlace K) (hv : v.p ∈ T) (hb : ¬ b (SPlace.finite v hv)) :
    Nat.card (epsilonKernel A r hn b) = 1 := by
  have : Subsingleton (epsilonKernel A r hn b) := by
    constructor
    intro f g
    exact Subtype.ext (hom_ext fun x => ((f.prop (SPlace.finite v hv) hb) x).trans
      ((g.prop (SPlace.finite v hv) hb) x).symm)
  have : Nonempty (epsilonKernel A r hn b) := by
    refine ⟨⟨0,?_⟩⟩
    rintro ⟨w|w,hw⟩ _
    · exact fun _ => rfl
    · intro s hs
      exact ⟨0,fun x => by simp⟩
  exact Nat.card_unique

lemma epsilon_real (hk : KilledBy n A) (v : IPlace K) (hv : v.IsReal)
    (hb : ¬ b (SPlace.infinite v)) :
    Nat.card (epsilonKernel A r hn b) * Nat.card ((A.loc r (.infinite v)).H 0) ≤ Nat.card A := by
  let D := A.loc r (.infinite v)
  have := (genuine_real v).mp hv
  obtain ⟨s,hs⟩ := exists_ne (1 : GalAbs v.Completion)
  have : DiscreteTopology (GalAbs (Place.infinite v).Completion) := discrete_arch v
  rw [Nat.card_congr D.h0Equiv.toEquiv]
  apply small_quotient A r hn b hk D.invariants.toAddSubgroup
  intro f x hx
  have h := (tate_iff A r hn f.val hk _).mp (f.prop (SPlace.infinite v) hb)
  exact (real_trace (f.val.loc r (.infinite v)) (generates_arch v hs)
    (local_sign r hn v s hs)).mp h ⟨x,hx⟩

#print axioms epsilon_at_most
#print axioms epsilon_trivial
#print axioms epsilon_real

end Harbater.Relations
