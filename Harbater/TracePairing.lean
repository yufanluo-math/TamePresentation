module
public import Harbater.OtherPlaces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.TopDuality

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
set_option maxHeartbeats 2900000
variable {K : Type} [Field K] [NumberField K] [Places K]
  {T : Finset Nat.Primes} {p : Nat.Primes}
open CRep.TopDuality
variable {n : ℕ} [NeZero n] (A : CRep ℤ (GalS K T)) (r : Ref K)
  (hn : SupportedOn T n) (b : SPlace K T → Prop)

lemma dual_annihilator {V E : Type} [AddCommGroup V] [Finite V]
    (U : AddSubgroup V) (t : E → QModZ.Dual V) (ht : Bijective t) (P : E → Prop)
    (hp : ∀ e, P e ↔ ∀ x ∈ U, t e x = 0) :
    Nat.card (V ⧸ U) = Nat.card {e // P e} := by
  let q := QuotientAddGroup.mk' U
  let f (e : {e // P e}) : QModZ.Dual (V ⧸ U) :=
    QuotientAddGroup.lift U (t e.val) (fun x hx => (hp e.val).mp e.prop x hx)
  have hinj : Injective f := by
    intro a c h
    exact Subtype.ext (ht.1 (DFunLike.ext _ _ fun x => DFunLike.congr_fun h (q x)))
  have hsur : Surjective f := by
    intro χ
    obtain ⟨e,he⟩ := ht.2 (χ.comp q)
    have hy : P e := by
      apply (hp e).mpr
      intro x hx
      rw [he,AddMonoidHom.comp_apply,show q x = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hx,
        map_zero]
    refine ⟨⟨e,hy⟩,DFunLike.ext _ _ fun x => ?_⟩
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective U x
    exact DFunLike.congr_fun he y
  rw [← QModZ.card_dual]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj,hsur⟩)).symm

/-- The coefficient morphisms annihilated on local degree two. -/
def nullAt (f : A ⟶ muS K n hn) : Prop :=
  ∀ v : SPlace K T, ¬ b v → ∀ x, (f.loc r v).H 2 x = 0

abbrev Null := {f : A ⟶ muS K n hn // nullAt A r hn b f}

variable [Fintype (SPlace K T)]
lemma null_iff (f : A ⟶ muS K n hn) :
    nullAt A r hn b f ↔ ∀ x ∈ (otherMap A r b).range, TopDuality.trace r hn (f.Hc r 3 x) = 0 := by
  have cy : (muS K n hn).absGal.IsCycl n :=
    ⟨⟨NeZero.ne _, inferInstance, muRep.card ..⟩, muRep.rho_eq_cycMod⟩
  have comm (v : SPlace K T) (x) :
      (muS K n hn).toCompactAt r v 2 ((f.loc r v).H 2 x) =
        f.Hc r 3 (A.toCompactAt r v 2 x) :=
    ConcreteCategory.congr_hom (toCompactAt_naturality r f v 2) x
  constructor
  · rintro h _ ⟨x,rfl⟩
    change TopDuality.trace r hn (f.Hc r 3 (∑ j : Other b, A.toCompactAt r j.val 2 (x j))) = 0
    rw [map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro v _
    rw [← comm,h _ v.prop,map_zero,map_zero]
  · intro h v hv x
    apply cy.injective_toCompactAt hn r v
    rw [map_zero,comm]
    apply (TopDuality.good_trace r hn).inj
    erw [map_zero]
    exact h _ (other_range A r b v hv x)

theorem coker_equation [Finite A] [DiscreteTopology A] (hk : KilledBy n A) :
    Nat.card (otherCoker A r b) = Nat.card (Null A r hn b) := by
  have := A.finite_Hc r (hk.admissible hn) 3
  exact dual_annihilator (otherMap A r b).range _ (TopDuality.bijective_global r hn A hk)
    (nullAt A r hn b) (null_iff A r hn b)

#print axioms coker_equation

end Harbater.Relations
