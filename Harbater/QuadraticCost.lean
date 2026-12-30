module
public import Harbater.Interaction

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
open Tame
variable [R.World] {E : Level} {i j : Bool} {n : ℕ}
variable {S : Support} {V : Cut Pole} {b c d : Paint E} {p t : Cut ℝ}


variable {P Q V : Cut Board}

def pairLen (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]
    (d : Board) (P Q : Cut Board) :=
  (elen ((Slot.corner (film R k m) Q P).obj d)).toReal

lemma interaction_eq (x y : Board) :
    interaction y x =
      x.width false * y.width true + x.width true * y.width false -
        ((x.seam false true) + (y.seam false true)).energy +
        (x.seam false true).energy + (y.seam false true).energy := by
  simp only [interaction,half_cross,map_add,LinearMap.add_apply]
  rw [Seam.crossLinear_comm (y.seam false true) (x.seam false true)]
  ring

/-- q is applied after p. The indices of KSlot run in reverse order. -/
theorem quadratic (hb : R.b = 1) (hm : 1 < m) (d : Board) (h : FrameRule Q P V) :
    branchLen R k m d P + branchLen R k m d Q ≤
      branchLen R k m d (P+Q) + pairLen R k m d P Q ∧
    pairLen R k m d P Q / testLog m =
      P.val.width false * Q.val.width true + P.val.width true * Q.val.width false -
        ((P.val.seam false true) + (Q.val.seam false true)).energy +
        (P.val.seam false true).energy + (Q.val.seam false true).energy := by
  rw [pairLen,corner_euler R k m d h]
  refine ⟨mixed_bound R k m d h,?_⟩
  rw [cost_mixed R k m hb hm,mul_div_cancel_left₀ _ (testLog_pos _).ne',interaction_eq]

theorem quadratic_scale (hb : R.b = 1) (hm : 1 < m) (d e : Board)
    {P' Q' V' : Cut Board} (h : FrameRule Q P V) (h' : FrameRule Q' P' V')
    (a : ℝ) (hp : P'.val = a • P.val) (hq : Q'.val = a • Q.val) :
    pairLen R k m e P' Q' = pairLen R k m d P Q * a^2 := by
  rw [pairLen,pairLen,corner_euler R k m e h',corner_euler R k m d h,
    cost_mixed R k m hb hm,cost_mixed R k m hb hm,hp,hq,interaction_smul,mul_assoc]

#print axioms quadratic
#print axioms quadratic_scale

end Harbater.Window
