module
public import Harbater.RealTrace
public import Harbater.TracePairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface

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
set_option maxHeartbeats 850000
variable {K : Type} [Field K] [NumberField K] [Places K]
  {T : Finset Nat.Primes} {p : Nat.Primes}
open CRep.TopDuality
variable {n : ℕ} [NeZero n] (A : CRep ℤ (GalS K T)) (r : Ref K)
  (hn : SupportedOn T n) (b : SPlace K T → Prop)
variable (f : A ⟶ muS K n hn)

/-- On a finite place this is ordinary restriction to H⁰. At a real
place it is zero restriction to Tate H⁰, written out as membership in
the norm image on Hom(A,μ). The condition at a complex place is empty. -/
def tateZero : Place K → Prop
  | .finite _ => ∀ x, f x = 0
  | .infinite v =>
    ∀ s : GalAbs v.Completion, s ≠ 1 →
      ∃ t : A →+ muS K n hn, ∀ x, f x = t x +
        ((muS K n hn).loc r (.infinite v)).ρ s (t ((A.loc r (.infinite v)).ρ s⁻¹ x))

abbrev epsilonKernel := {f : A ⟶ muS K n hn //
  ∀ v : SPlace K T, ¬ b v → tateZero A r hn f v.val}

lemma local_sign (v : IPlace K) (s : GalAbs v.Completion) (hs : s ≠ 1)
    (y : muS K n hn) : ((muS K n hn).loc r (.infinite v)).ρ s y = -y := by
  let u := muS.atPlace K n hn r (.infinite v)
  have all (w : Place K) : IsIso (muS.atPlace K n hn r w) := inferInstance
  have : IsIso u := all (.infinite v)
  apply (Hom.bijective u).1
  rw [u.comm,map_neg]
  exact sign_arch v hs _

lemma genuine_real (v : IPlace K) :
    v.IsReal ↔ Nontrivial (GalAbs v.Completion) := by
  have e := gal_degree v
  have : Finite (GalAbs v.Completion) :=
    Nat.finite_of_card_ne_zero (left_ne_zero_of_mul (by rw [gal_degree v]; decide))
  rw [← v.localDegree_eq_one_iff,← Finite.one_lt_card_iff_nontrivial]
  constructor
  · intro h
    rw [h,mul_one] at e
    omega
  · intro h
    have h1 := v.localDegree_pos
    nlinarith

variable [Finite A] [DiscreteTopology A]
lemma tate_iff (hk : KilledBy n A) (v : Place K) :
    tateZero A r hn f v ↔ ∀ x, (f.loc r v).H 2 x = 0 := by
  cases v with
  | finite w =>
    let u := muS.atPlace K n hn r (.finite w)
    have all (a : Place K) : IsIso (muS.atPlace K n hn r a) := inferInstance
    have : IsIso u := all (.finite w)
    constructor
    · intro hx
      have hf : f = 0 := hom_ext hx
      have e : f.loc r (.finite w) = 0 := hom_ext fun x => congrArg (·.hom x) hf
      intro x
      rw [e,Hom.H_zero]
      rfl
    · intro hx
      have hz : f.loc r (.finite w) ≫ u = 0 := by
        apply TopDuality.detect_local (F := w.Completion) (A.loc r (.finite w)) hk
        intro x
        rw [Hom.H_comp,ConcreteCategory.comp_apply,hx,map_zero]
      have h : f.loc r (.finite w) = 0 := by
        rw [← cancel_mono u,Limits.zero_comp,hz]
      exact fun x => congrArg (·.hom x) h
  | infinite w =>
    have : DiscreteTopology (GalAbs (Place.infinite w).Completion) := discrete_arch w
    have cy : CyclicOf n ((muS K n hn).loc r (.infinite w)) :=
      ⟨NeZero.ne n,inferInstanceAs (IsAddCyclic (muRep K n)),muS.card K n hn⟩
    have eq (s : GalAbs w.Completion) (hs : s ≠ 1) :=
      (real_trace (f.loc r (.infinite w)) (generates_arch w hs) (local_sign r hn w s hs)).trans
        (kernel_norm (f.loc r (.infinite w)) (generates_arch w hs) (local_sign r hn w s hs) cy hk)
    constructor
    · intro hx
      rcases subsingleton_or_nontrivial (GalAbs w.Completion) with sub|nt
      · have : Subsingleton (GalAbs (Place.infinite w).Completion) := sub
        have := (A.loc r (.infinite w)).subsingleton_H_of_subsingleton (i:=2) (by decide)
        intro x
        rw [Subsingleton.elim x 0,map_zero]
      · obtain ⟨s,hs⟩ := exists_ne (1 : GalAbs w.Completion)
        exact (eq s hs).mpr (hx s hs)
    · exact fun h s hs => (eq s hs).mp h

lemma epsilon_equation [Fintype (SPlace K T)] (hk : KilledBy n A) :
    Nat.card (otherCoker A r b) = Nat.card (epsilonKernel A r hn b) := by
  rw [coker_equation A r hn b hk]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun g =>
    forall_congr' fun v => imp_congr_right fun _ => (tate_iff A r hn g hk v.val).symm))

#print axioms genuine_real
#print axioms epsilon_equation

end Harbater.Relations
