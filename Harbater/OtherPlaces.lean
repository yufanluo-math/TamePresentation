module
public import Harbater.EulerKernel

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
set_option maxHeartbeats 460000
variable {K : Type} [Field K] [NumberField K] [Places K]
  {T : Finset Nat.Primes} {p : Nat.Primes}
variable (A : CRep ℤ (GalS K T)) (r : Ref K)
variable [Fintype (SPlace K T)] (b : SPlace K T → Prop)

abbrev Other {V : Type} (b : V → Prop) := {v : V // ¬ b v}
abbrev OtherH := ∀ v : Other b, (A.loc r v.val).H 2

def otherMap : OtherH A r b →+ A.Hc r 3 where
  toFun x := ∑ v : Other b, A.toCompactAt r v.val 2 (x v)
  map_add' x y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_zero' := by simp

abbrev otherCoker := A.Hc r 3 ⧸ (otherMap A r b).range

lemma other_card :
    Nat.card (A.Hc r 3) = Nat.card (otherMap A r b).range * Nat.card (otherCoker A r b) :=
  by rw [(otherMap A r b).range.card_eq_card_quotient_mul_card_addSubgroup,mul_comm]

lemma other_range (v : SPlace K T) (hv : ¬ b v) (x : (A.loc r v).H 2) :
    A.toCompactAt r v 2 x ∈ (otherMap A r b).range := by
  let w : Other b := ⟨v,hv⟩
  refine ⟨Pi.single w x,?_⟩
  change ∑ j : Other b, A.toCompactAt r j.val 2 ((Pi.single w x : OtherH A r b) j) = _
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,map_zero]

def otherRestrict : A.H 2 →+ OtherH A r b where
  toFun x v := A.locAtH r v.val 2 x
  map_add' x y := funext fun v => map_add (A.locAtH r v.val 2).hom x y
  map_zero' := funext fun v => map_zero (A.locAtH r v.val 2).hom

lemma other_zero (x : A.H 2) (h : ∀ v, b v → A.locAtH r v 2 x = 0) :
    otherMap A r b (otherRestrict A r b x) = 0 := by
  have h0 : A.toCompact r 2 (A.locH r 2 x) = 0 :=
    ((A.loc_exact₃ r 2).ex _).mpr ⟨x,rfl⟩
  rw [← A.sum_toCompactAt, ← Fintype.sum_subtype_add_sum_subtype b] at h0
  have loc (v : SPlace K T) : A.localProj r v 2 (A.locH r 2 x) = A.locAtH r v 2 x :=
    A.localHEquiv_locH r _ _ _
  simp only [loc] at h0
  have u : ∑ v : {v // b v}, A.toCompactAt r v.val 2 (A.locAtH r v.val 2 x) = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [h _ v.prop,map_zero]
  rw [u,zero_add] at h0
  exact h0

omit [Fintype (SPlace K T)] in
lemma other_ker (x : A.H 2) (h : ∀ v, b v → A.locAtH r v 2 x = 0)
    (ho : otherRestrict A r b x = 0) : x ∈ locKernel A r := by
  change A.locH r 2 x = 0
  apply (A.localHEquiv r 2).injective
  funext v
  rw [A.localHEquiv_locH,map_zero,Pi.zero_apply]
  by_cases hv : b v
  · exact h _ hv
  · exact congrFun ho ⟨v,hv⟩

#print axioms other_zero
#print axioms other_ker

omit [Fintype (SPlace K T)] in
lemma finite_other [Finite A] [DiscreteTopology A] : Finite (OtherH A r b) := by
  have (v : Other b) : Finite ((A.loc r v.val).H 2) := finite_H_place v.val.val (A.loc r v.val) 2
  unfold OtherH
  infer_instance

lemma card_additive {V W : Type} [AddCommGroup V] [AddCommGroup W] (f : V →+ W) :
    Nat.card V = Nat.card f.ker * Nat.card f.range := by
  rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,mul_comm]

/-- A submodule supported away from the test places has cardinal
at most the kernel of localization times the kernel of the other sum. -/
lemma other_bound [Finite A] [DiscreteTopology A] [Finite (A.H 2)]
    (U : AddSubgroup (A.H 2)) (h : ∀ x ∈ U, ∀ v, b v → A.locAtH r v 2 x = 0) :
    Nat.card U * Nat.card (otherMap A r b).range ≤
      Nat.card (locKernel A r) * Nat.card (OtherH A r b) := by
  have := finite_other A r b
  let f := (otherRestrict A r b).comp U.subtype
  have k : Nat.card f.ker ≤ Nat.card (locKernel A r) :=
    Nat.card_le_card_of_injective (fun x : f.ker =>
      (⟨x.val.val,other_ker A r b _ (h _ x.val.prop) x.prop⟩ : locKernel A r))
        fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : locKernel A r => z.val) e))
  have s : f.range ≤ (otherMap A r b).ker := by
    rintro _ ⟨x,rfl⟩
    exact other_zero A r b _ (h _ x.prop)
  have l := Nat.card_le_card_of_injective (AddSubgroup.inclusion s) (AddSubgroup.inclusion_injective s)
  rw [card_additive f,card_additive (otherMap A r b),← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul k l)

#print axioms other_bound

end Harbater.Relations
