module
public import Harbater.Offset
public import Harbater.Superpose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module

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
open Tame
variable [R.World] {E : Level} {i j : Bool} {n : ℕ}

def clipR (a : ℝ) : Cut ℝ := ⟨max 0 a, le_max_left ..⟩

@[simp] lemma clipR_val {t : ℝ} (ht : 0 ≤ t) : (clipR t).val = t := max_eq_right ht

def wash (c : Paint E) (t : ℝ) : Paint E :=
  ⟨(clipR t).val • c.val,fun g => mul_nonneg (clipR t).prop (c.prop g)⟩

def focus (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]
    (D : Pole × Pole) (x : Cut Board) : Mask R k m D :=
  view R k m D (incImage (H0 (film R k m)) (picture D) x)

lemma focus_anti {x y : Cut Board} (h : x ≤ y) :
    focus R k m D y ≤ focus R k m D x :=
  (view R k m D).monotone (incImage_anti _ _ h)

variable (hb : R.b = 1) (hm : 1 < m)
include hb hm

lemma scales (D : Pole × Pole) (s : Cut Seam) (u : ℝ → Cut Seam)
    (hc : ∀ t, (u t).val.Compact) (h : ∀ t, 0 ≤ t → (u t).val = t • s.val) :
    LimitRead (fun t => slice R k m D (u t)) := by
  refine (represented (k := k) hb hm D ((Rx.ofSeam_nonneg _).mpr
    (show 0 ≤ s.val.toProfile from s.prop))).of_level ?_
  intro t ht _
  rw [tests R k m hb hm D _ (hc t),← Rx.ofSeam_smul, PairSheet.kernel_ofSeam,
    h _ ht, Seam.toProfile_smul]

lemma scales_paint (D : Pole × Pole) (hij : i ≠ j) (n : ℕ) (c : Paint E) :
    LimitRead (fun t => focus R k m D (paint i j n (wash c t))) := by
  have h : ∀ t, 0 ≤ t → (tint n (wash c t)).val = t • (tint n c).val := by
    intro t ht
    change ink E n ((clipR t).val • c.val) = t • ink E n c.val
    rw [clipR_val ht,map_smul]
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact scales hb hm D (tint n c) (fun t => tint n (wash c t))
      (fun t => ink_compact E n _) h
  · have a := scales (k := k) hb hm D (revCut (tint n c))
      (fun t => revCut (tint n (wash c t))) (fun t => (ink_compact E n _).transpose)
      (by intro t ht; rw [coe_revCut,coe_revCut,h _ ht,SMulFlip.rev_smul])
    simp only [slice,seamCut_rev] at a
    exact a
  · exact (hij rfl).elim

lemma scales_pin (D : Pole × Pole) (i : Bool) (V : Cut Pole) :
    LimitRead (fun t => focus R k m D (bar i V (clipR t))) := by
  cases i
  · refine (represented (k := k) hb hm D ((Rx.ofPins_nonneg (V.val,0)).mpr
      ⟨V.prop,le_rfl⟩)).of_level ?_
    intro t ht _
    change _ = focus R k m D (mark false (bars V (clipR t)))
    rw [← duoL,focus,measure_lower,← Rx.ofPins_smul]
    simp [PairSheet.kernel_eq,Rx.ofPins,Rx.pins,bars,clipR,max_eq_right ht]
    rfl
  · refine (represented (k := k) hb hm D ((Rx.ofPins_nonneg (0,V.val)).mpr
      ⟨le_rfl,V.prop⟩)).of_level ?_
    intro t ht _
    change _ = focus R k m D (mark true (bars V (clipR t)))
    rw [← duoR,focus,measure_lower,← Rx.ofPins_smul]
    simp [PairSheet.kernel_eq,Rx.ofPins,Rx.pins,bars,clipR,max_eq_right ht]
    rfl

#print axioms scales_paint
#print axioms scales_pin

end Harbater.Window
