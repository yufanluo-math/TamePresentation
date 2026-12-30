module
public import Harbater.Offset
public import Harbater.Superpose

@[expose] public noncomputable section
namespace Harbater.Window
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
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


variable {x y z : R.B.up.L U (cyc m)} {V : Mask R k m D}

lemma fits_of_occurs (h : occurs k D x V) : fits k D x :=
  occurs_top.mp (Subobject.part_mono ((R.labelChart_le m _ _).mpr (show V ≤ ⊤ from le_top)) h)

def Determined (x y z : R.B.up.L U (cyc m)) : Prop :=
  ∀ u v, x u = x v → y u = y v → z u = z v

omit [NeZero m] in
lemma fits_of_function (hx : fits k D x) (hy : fits k D y) (hf : Determined x y z) :
    fits k D z := fun u v h => hf u v (hx u v h) (hy u v h)

lemma inherited (hx : fits k D x) (hy : fits k D y) (hf : Determined x y z) :
    Inherits (spanLabel k D x) (spanLabel k D y) (spanLabel k D z) :=
  fun _ hv h₁ h₂ => combine hv hx hy (fits_of_function hx hy hf) h₁ h₂ hf

variable [R.World] (hb : R.b = 1) (hm : 1 < m)
include hb hm

/-- Every finite-valued function of x and y has the predicate Determined.
The conclusion is on the actual class represented by that function. -/
theorem simple_function {P Q : Rx} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hx : occurs k D x ((R.pairSheet k m).kernel D P))
    (hy : occurs k D y ((R.pairSheet k m).kernel D Q)) (hf : Determined x y z)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    occurs k D z ((R.pairSheet k m).kernel D (t • P) ⊔
      (R.pairSheet k m).kernel D ((1-t) • Q)) := by
  have fx := fits_of_occurs hx
  have fy := fits_of_occurs hy
  apply (span_le (fits_of_function fx fy hf)).mp
  refine simple hb hm (represented hb hm D hp) (represented hb hm D hq) ?_ ?_
    (inherited fx fy hf) ht.le ht'.le
  · rw [one_smul]; exact (span_le fx).mpr hx
  · rw [one_smul]; exact (span_le fy).mpr hy

/-- The second prescription is activated after a delay. The first
input is required only at rational levels. The output holds at all
real levels in the interval. -/
theorem strong_function {P Q V : Rx} (hp : 0 ≤ P) (hq : 0 ≤ Q) (hv : 0 ≤ V)
    {d : ℝ} (hd : 0 ≤ d)
    (hx : ∀ t : ℚ, 0 < t → t < 1 →
       occurs k D x (((R.pairSheet k m).kernel D ((t:ℝ) • P) ⊓
         (R.pairSheet k m).kernel D (bias d t • Q)) ⊔
         (R.pairSheet k m).kernel D ((1-(t:ℝ)) • V)))
    (hy : occurs k D y ((R.pairSheet k m).kernel D V)) (hf : Determined x y z)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    occurs k D z (((R.pairSheet k m).kernel D (s • P) ⊓
       (R.pairSheet k m).kernel D (bias d s • Q)) ⊔
       (R.pairSheet k m).kernel D ((1-s) • V)) := by
  have fx := fits_of_occurs (hx (1/2) (by norm_num) (by norm_num))
  have fy := fits_of_occurs hy
  apply (span_le (fits_of_function fx fy hf)).mp
  refine sharp_split hb hm (blend (represented hb hm D hp) (represented hb hm D hq) hd)
    (represented hb hm D hv) (fun t l u => (span_le fx).mpr (hx t l u)) ?_
    (inherited fx fy hf) hs.le hs'.le
  rw [one_smul]
  exact (span_le fy).mpr hy

#print axioms simple_function
#print axioms strong_function

end Harbater.Window
