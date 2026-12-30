module
public import Harbater.RealClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1800000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : CRep ℤ G} {s : G}
open CRep.Sign
variable {Y : CRep ℤ G} (f : M ⟶ Y)

def Two.push (z : Two M) : Two Y :=
  ⟨f.cochains.f 2 z.c, CochainComplex.d_f_zero _ _ _ z.dc⟩

lemma Two.push_class (z : Two M) : (z.push f).cl = f.H 2 z.cl :=
  (CochainComplex.homologyMap_cls _ _ _ _).symm

lemma Two.push_val (z : Two M) (x y : G) : (z.push f).val x y = f (z.val x y) := rfl

variable [DiscreteTopology G] [DiscreteTopology M] [DiscreteTopology Y]
lemma real_trace (h : Generates s) (sign : ∀ y, Y.ρ s y = -y) :
    (∀ x, f.H 2 x = 0) ↔ ∀ x : M.invariants, f x.val = 0 := by
  have test (z : Two M) : f.H 2 z.cl = 0 ↔ f (z.atInvolution s) = 0 := by
    let w : Two Y := ⟨0,map_zero _⟩
    have wz : w.cl = 0 := Y.cochains.cls_zero _
    have we : w.atInvolution s = 0 := by change (0:Y) + 0 = _; exact add_zero _
    have ze : (z.push f).atInvolution s = f (z.atInvolution s) := by
      rw [Two.atInvolution,Two.push_val,Two.push_val,Two.atInvolution,map_add]
    rw [← z.push_class f,← wz,real_eq h,ze,we,sub_zero]
    constructor
    · rintro ⟨x,hx⟩
      rw [← hx,Sign.norm_apply,sign,neg_add_cancel]
    · intro he
      rw [he]
      exact AddSubgroup.zero_mem _
  constructor
  · intro all x
    obtain ⟨z,hz⟩ := real_surj h x
    exact hz ▸ (test z).mp (all _)
  · intro all t
    obtain ⟨z,rfl⟩ := Two.choose_rep t
    exact (test z).mpr (all ⟨_,z.at_fixed h⟩)

omit [IsTopologicalGroup G] [DiscreteTopology M] [DiscreteTopology G] [DiscreteTopology Y] in
lemma kernel_norm {n : ℕ} (h : Generates s) (sign : ∀ y, Y.ρ s y = -y)
    (cy : CyclicOf n Y) (hk : KilledBy n M) :
    (∀ x : M.invariants, f x.val = 0) ↔
      ∃ t : M →+ Y, ∀ x, f x = t x + Y.ρ s (t (M.ρ s⁻¹ x)) := by
  have si : s⁻¹ = s := inv_eq_of_mul_eq_one_right h.mul
  constructor
  · intro h0
    let b : M →+ M := AddMonoidHom.id _ - (M.ρ s).toAddMonoidHom
    have le : b.ker ≤ f.hom.toAddMonoidHom.ker := by
      intro x hx
      change x - M.ρ s x = 0 at hx
      apply h0 ⟨x,?_⟩
      intro g
      rcases h.cases g with rfl|rfl
      · simp
      · exact (sub_eq_zero.mp hx).symm
    obtain ⟨t,ht⟩ := cy.factor hk b f.hom.toAddMonoidHom le
    refine ⟨t,fun x => ?_⟩
    rw [si,sign,← sub_eq_add_neg,← map_sub]
    exact (DFunLike.congr_fun ht x).symm
  · rintro ⟨t,ht⟩ x
    rw [ht,x.prop,sign,add_neg_cancel]

#print axioms real_trace
#print axioms kernel_norm

end Harbater.Relations
