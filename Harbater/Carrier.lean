module
public import Harbater.Reads

@[expose] public noncomputable section
namespace Harbater.Window
open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSD BSD.SharedCat BSD.P2
open scoped Classical Cut ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

open Log P3 P3.CoeffMod Realization Box Rect Subobject
open Probe Probe.Stone PairSheet
variable {R : Realization} {k : Bool ↪ ℝ} {m : ℕ} [NeZero m]
  {D : Pole × Pole} {U : R.sat.C}

lemma mask_top (R : Realization) (k : Bool ↪ ℝ) (m : ℕ) [NeZero m] (D : Pole × Pole) :
    showMask R k m D ⊤ = R.labels (R.pairWindow k D) (cyc m) := by
  unfold showMask Realization.labelChart
  rw [OrderIso.map_top, Subobject.push_top,imageSubobject_mono]
  exact mk_arrow _

lemma mask_iInf {ι : Type*} [Nonempty ι] (x : ι → Mask R k m D) :
    showMask R k m D (⨅ i, x i) = ⨅ i, showMask R k m D (x i) := by
  unfold showMask Realization.labelChart
  rw [OrderIso.map_iInf,push_iInf]

def occurs (k : Bool ↪ ℝ) (D : Pole × Pole) (x : R.B.up.L U (cyc m))
    (V : Mask R k m D) : Prop := (showMask R k m D V).part (R.q.up.cls x)

def fits (k : Bool ↪ ℝ) (D : Pole × Pole) (x : R.B.up.L U (cyc m)) : Prop :=
  (R.field (R.pairWindow k D)).read x

def spanLabel (k : Bool ↪ ℝ) (D : Pole × Pole) (x : R.B.up.L U (cyc m)) : Mask R k m D :=
  ⨅ V : {V // occurs k D x V}, V.val

variable {x : R.B.up.L U (cyc m)} {V : Mask R k m D}

lemma occurs_top : occurs k D x ⊤ ↔ fits k D x := by
  rw [occurs,mask_top]
  exact Privacy.cls_group_iff (R.q_le_field _) _

lemma span_le (hx : fits k D x) : spanLabel k D x ≤ V ↔ occurs k D x V := by
  have hn : Nonempty {S // occurs k D x S} := ⟨⟨⊤,occurs_top.mpr hx⟩⟩
  constructor
  · intro h
    apply Subobject.part_mono ((R.labelChart_le m _ _).mpr h)
    unfold spanLabel
    change (showMask R k m D (⨅ W : {V // occurs k D x V}, W.val)).part (R.q.up.cls x)
    rw [mask_iInf,Subobject.part_iInf,RAb.Part.iInf_apply]
    exact fun i => i.property
  · exact fun h => iInf_le (fun W : {S // occurs k D x S} => W.val) ⟨V,h⟩

lemma visible_iff (hx : fits k D x) {S : R.B.up.Privacy}
    (hle : R.q.up ≤ S) (he : showMask R k m D V = S.group R.q.up (cyc m)) :
    spanLabel k D x ≤ V ↔ S.read x := by
  rw [span_le hx,occurs,he,Privacy.cls_group_iff hle]

lemma combine {y z : R.B.up.L U (cyc m)} (hv : Visible R k m V)
    (hx : fits k D x) (hy : fits k D y) (hz : fits k D z)
    (xf : spanLabel k D x ≤ V) (yf : spanLabel k D y ≤ V)
    (f : ∀ u v, x u = x v → y u = y v → z u = z v) : spanLabel k D z ≤ V := by
  obtain ⟨S,hs,h⟩ := hv
  have a := (visible_iff hx hs h).mp xf
  have b := (visible_iff hy hs h).mp yf
  exact (visible_iff hz hs h).mpr fun u v hu => f u v (a u v hu) (b u v hu)

#print axioms combine

end Harbater.Window
