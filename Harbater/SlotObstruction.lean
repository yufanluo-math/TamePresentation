module
public import Harbater.Kill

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

/-- The subobject of the double restriction represented by a class in the first cut. -/
def obs (R : ChDiagram T C) (d : T) (b p q : Cut T)
    (Z : Subobject ((H0 R).obj d)) : Subobject ((corner R p q).obj (d-b.val)) :=
  push ((readPair R p q).app _) (pull ((H0 R).map (backStep d b)) Z)

def zone (R : ChDiagram T C) (d : T) (b p q : Cut T) : Subobject ((H0 R).obj d) :=
  push ((H0 R).map (backStep d b)) (kernelSubobject ((readPair R p q).app _))

lemma pair_zone (R : ChDiagram T C) (d : T) (b p q : Cut T) :
    incImage (H0 R) d (p+b) ⊔ incImage (H0 R) d (q+b) ≤ zone R d b p q := by
  rw [zone,← Widen.push_inc _ (sub_add_cancel ..) (backStep d b),
      ← Widen.push_inc _ (sub_add_cancel ..) (backStep d b),sup_comm,← push_sup]
  exact push_mono _ (pair_bound ..)

variable {Z : Subobject ((H0 R).obj d)}

lemma advance (f : d ⟶ e) (b : Cut T) (hZ : Z ≤ incImage (H0 R) d b)
    (a : d - b.val ⟶ e - b.val) :
    push ((H0 R).map f) Z = push ((H0 R).map (backStep e b))
      (push ((H0 R).map a) (pull ((H0 R).map (backStep d b)) Z)) := by
  rw [← push_comp,← Functor.map_comp,show a ≫ backStep e b = backStep d b ≫ f
    from Subsingleton.elim ..,Functor.map_comp,push_comp]
  rw [incImage_eq] at hZ
  rw [push_pull_of_le hZ]

lemma kill_zone (hZ : Z ≤ incImage (H0 R) d b)
    (hv : d + v.val = e) (f : d ⟶ e) [Mono ((H0 R).map (backStep e b))] :
    Killed (H := corner R p q) (obs R d b p q Z) v ↔ push ((H0 R).map f) Z ≤ zone R e b p q := by
  let a := homOfLE (sub_le_sub_right f.le b.val)
  have he : d-b.val+v.val = e-b.val := by rw [← hv]; abel
  have h : Killed (H := corner R p q) (obs R d b p q Z) v ↔
      push ((corner R p q).map a) (obs R d b p q Z) = ⊥ := killed_at he a
  rw [h,obs,← push_comp,← (readPair R p q).naturality a,push_comp,
    push_eq_bot_iff,advance f b hZ a,zone,push_le_push_iff]

#print axioms kill_zone

end Harbater.Slot
