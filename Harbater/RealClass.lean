module
public import Harbater.DegreeTwo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ArchSign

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

lemma Two.one_left (z : Two M) (x : G) : z.val 1 x = z.val 1 1 := by
  have h := z.cycle 1 1 x
  simpa using sub_eq_zero.mp h
lemma Two.one_right (z : Two M) (x : G) : z.val x 1 = M.ρ x (z.val 1 1) := by
  have h := z.cycle x 1 1
  simpa using (sub_eq_zero.mp h).symm

def Two.atInvolution (z : Two M) (s : G) : M := z.val s s + z.val 1 1

lemma Two.at_fixed (z : Two M) (h : Generates s) :
    z.atInvolution s ∈ M.invariants := by
  intro g
  rcases h.cases g with rfl|hg
  · simp
  subst g
  have e := z.cycle s s s
  rw [h.mul,z.one_left s,z.one_right s,sub_add_eq_add_sub,sub_eq_zero,sub_eq_iff_eq_add] at e
  rw [atInvolution,map_add,e]

omit [IsTopologicalGroup G] in
lemma norm_fixed (h : Generates s) (x : M) : Sign.norm M s x ∈ M.invariants := by
  intro g
  rcases h.cases g with rfl|rfl
  · simp
  rw [Sign.norm_apply,map_add,← mul_apply_eq_comp,← map_mul,h.mul,map_one]
  exact add_comm .. 

variable [DiscreteTopology G] [DiscreteTopology M]
lemma real_eq (h : Generates s) (z w : Two M) : z.cl = w.cl ↔
    z.atInvolution s - w.atInvolution s ∈ (Sign.norm M s).range := by
  rw [z.eq_iff]
  constructor
  · rintro ⟨a,_,ha⟩
    refine ⟨a s,?_⟩
    rw [Two.atInvolution,Two.atInvolution,add_sub_add_comm,← ha,← ha]
    simp only [diff,Sign.norm_apply,h.mul,one_mul,map_one,one_apply_eq_self]
    abel
  · rintro ⟨x,hx⟩
    let a (g : G) := if g = 1 then z.val 1 1 - w.val 1 1 else x
    have a1 : a 1 = z.val 1 1 - w.val 1 1 := ite_eq_left rfl
    have as : a s = x := ite_eq_right h.ne
    refine ⟨a, continuous_of_discreteTopology,?_⟩
    intro g t
    rcases h.cases g with rfl|rfl
    · rw [diff,one_mul,map_one,one_apply_eq_self,sub_self,zero_add,a1,
        z.one_left t,w.one_left t]
    rcases h.cases t with rfl|rfl
    · rw [diff,mul_one,sub_add_cancel,a1,map_sub,z.one_right g,w.one_right g]
    rw [diff,h.mul,a1,as,sub_add_eq_add_sub,← Sign.norm_apply,hx,
        Two.atInvolution,Two.atInvolution]
    abel

lemma real_surj (h : Generates s) (x : M.invariants) :
    ∃ z : Two M, z.atInvolution s = x.val := by
  let c (g k : G) : M := if g = 1 ∨ k = 1 then 0 else x.val
  have hs : M.ρ s x.val = x.val := x.prop s
  have e (g i k : G) : M.ρ g (c i k) - c (g*i) k + c g (i*k) - c g i = 0 := by
    rcases h.cases g with rfl|rfl <;> rcases h.cases i with rfl|rfl <;>
      rcases h.cases k with rfl|rfl <;> simp [c,h.mul,h.ne,hs]
  obtain ⟨z,hz⟩ := Two.of_fun c continuous_of_discreteTopology e
  exact ⟨z,by simp [Two.atInvolution,hz,c,h.ne]⟩

#print axioms real_eq
#print axioms real_surj

end Harbater.Relations
