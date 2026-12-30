module
public import Harbater.RealClass
public import Harbater.OtherPlaces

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
variable [DiscreteTopology G] [DiscreteTopology M]

lemma card_real_two (h : Generates s) :
    Nat.card (M.H 2) * Nat.card (Sign.norm M s).range = Nat.card M.invariants := by
  choose z hz using fun x : M.H 2 => Two.choose_rep x
  let F (u : M.H 2 × (Sign.norm M s).range) : M.invariants :=
    ⟨(z u.1).atInvolution s + u.2.val,M.invariants.add_mem
      ((z u.1).at_fixed h) (by
        obtain ⟨a,ha⟩ := u.2.prop
        rw [← ha]
        exact norm_fixed h a)⟩
  have inj : Injective F := by
    rintro ⟨x,a⟩ ⟨y,b⟩ e
    have ee : (z x).atInvolution s + a.val = (z y).atInvolution s + b.val :=
      congrArg (fun t : M.invariants => t.val) e
    have he : (z x).atInvolution s - (z y).atInvolution s = b.val - a.val := by
      rw [sub_eq_sub_iff_add_eq_add,ee,add_comm b.val]
    have xy : x = y := (hz x).symm.trans (((real_eq h _ _).mpr
      (he.symm ▸ (Sign.norm M s).range.sub_mem b.prop a.prop)).trans (hz y))
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel ee))
  have sur : Surjective F := by
    intro x
    obtain ⟨w,hw⟩ := real_surj h x
    have he := (real_eq h w (z w.cl)).mp (hz w.cl).symm
    refine ⟨(w.cl,⟨_,he⟩),Subtype.ext ?_⟩
    change (z w.cl).atInvolution s + (w.atInvolution s - (z w.cl).atInvolution s) = x.val
    rw [add_comm,sub_add_cancel,hw]
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ ⟨inj,sur⟩)

omit [IsTopologicalGroup G] [DiscreteTopology M] in
lemma card_real_one (h : Generates s) :
    Nat.card M = Nat.card M.Z1 * Nat.card (Sign.norm M s).range := by
  let f (z : M.Z1) : (Sign.norm M s).ker := ⟨z s,norm_eval M h z⟩
  have hf : Bijective f := by
    refine ⟨fun _ _ e => eval_injective M h (congrArg (fun t : (Sign.norm M s).ker => t.val) e),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨z,hz⟩ := exists_eval M h _ hx
    exact ⟨z,Subtype.ext hz⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf)]
  exact card_additive _

lemma real_factor (h : Generates s) :
    Nat.card M * Nat.card (M.H 2) = Nat.card M.Z1 * Nat.card (M.H 0) := by
  rw [Nat.card_congr M.h0Equiv.toEquiv,← card_real_two h,card_real_one h]
  ac_rfl
#print axioms real_factor

end Harbater.Relations
