module
public import Harbater.Corner

@[expose] public noncomputable section
namespace Harbater.Slot
open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSD BSD.SharedCat BSD.P2
open scoped Classical Cut ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts
open Subobject FM
variable {C T : Type*} [Category* C] [Abelian C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {R : ChDiagram T C} {H : T ⥤ C} {d e : T} {p q b v : Cut T} {ps : List (Cut T)}
variable {w u : Cut T} {X : Subobject (H.obj d)}

def Killed (X : Subobject (H.obj d)) (v : Cut T) : Prop :=
  X.arrow ≫ H.map (stepR d v) = 0

lemma killed_iff (X : Subobject (H.obj d)) (v : Cut T) :
    Killed (H := H) X v ↔ push (H.map (stepR d v)) X = ⊥ := by
  rw [push_eq_bot_iff,le_kernel_iff]; rfl

lemma Killed.at' (h : Killed (H := H) X v) (he : d + v.val = e) (f : d ⟶ e) :
    X.arrow ≫ H.map f = 0 := by
  subst e; exact h

lemma killed_at (hv : d + v.val = e) (f : d ⟶ e) :
    Killed (H := H) X v ↔ push (H.map f) X = ⊥ := by
  subst e; exact killed_iff X v

lemma Killed.weaken (h : Killed (H := H) X v) (hv : v ≤ w) :
    Killed (H := H) X w := by
  let f : d + v.val ⟶ d + w.val := homOfLE (add_le_add_right (show v.val ≤ w.val from hv) d)
  rw [Killed,show stepR d w = stepR d v ≫ f from Subsingleton.elim ..,
    H.map_comp,← Category.assoc,show X.arrow ≫ H.map (stepR d v) = 0 from h,zero_comp]

lemma Killed.meet (sq : CartSq H u v)
    (hu : Killed (H := H) X (w+u)) (hv : Killed (H := H) X (w+v)) :
    Killed (H := H) X w := by
  apply (sq (d+w.val)).hom_ext
  · rw [Category.assoc,← H.map_comp,zero_comp]
    exact hu.at' (by change d+(w.val+u.val) = _; rw [add_assoc]) _
  · rw [Category.assoc,← H.map_comp,zero_comp]
    exact hv.at' (by change d+(w.val+v.val) = _; rw [add_assoc]) _

lemma Killed.trim (h : CutMono H u) (hu : Killed (H := H) X (w+u)) :
    Killed (H := H) X w := by
  have : Mono (H.map (stepR (d+w.val) u)) := h.at' rfl _
  rw [Killed,← cancel_mono (H.map (stepR (d+w.val) u)),Category.assoc,
    ← H.map_comp,zero_comp]
  exact hu.at' (by change d+(w.val+u.val) = _; rw [add_assoc]) _

lemma Killed.trim_guard (hc : SlotAcyclic R [u,v]) (hn : SlotNonneg R ps)
    (hg : IsGuard R ps v) {Z : Subobject ((H0 (KSlot R ps)).obj d)}
    (hu : Killed (H := H0 (KSlot R ps)) Z (w+u)) :
    Killed (H := H0 (KSlot R ps)) Z w :=
  by
    have hc' : CutMono (H0 (KSlot R ps)) u := fun a =>
      crt_guard_mono hc hn hg (sub_add_cancel a u.val) (backStep a u)
    exact Killed.trim hc' hu

#print axioms Killed.meet
#print axioms Killed.trim_guard

end Harbater.Slot
