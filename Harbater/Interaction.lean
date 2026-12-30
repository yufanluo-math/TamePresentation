module
public import Harbater.Flux
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls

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

open Log P3 P3.CoeffMod Realization Box Rect Subobject Filter
variable (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]
variable {i j : Bool} {n : ℕ} {E : Level} {p q : Cut Board}

-- As in P2.StdScale, scoped here because the standalone module is not imported.
local instance : SMulMass ℝ Pole where
  mass_smul _ _ := Pole.width_smul ..

def interaction (x y : Board) :=
  x.width false * y.width true + x.width true * y.width false -
    Seam.crossLinear (x.seam false true) (y.seam false true)

lemma interaction_smul (x y : Board) (a : ℝ) :
    interaction (a • x) (a • y) = interaction x y * a^2 := by
  simp only [interaction,Twist.width_smul,Twist.seam_smul,
    SeamTuple.atPair_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma half_cross (s : Seam) : s.energy = Seam.crossLinear s s / 2 := by
  rw [Seam.crossLinear_self]; ring

lemma second_difference (d x y : Board) :
    area d - area (d-y) - (area (d-x) - area (d-x-y)) = interaction x y := by
  simp only [area,interaction,half_cross,Twist.width_sub,Pi.sub_apply,
    Twist.seam_sub,SeamTuple.sub_apply,map_sub,LinearMap.sub_apply]
  rw [Seam.crossLinear_comm (y.seam false true) (x.seam false true)]
  ring

lemma cost_mixed (hb : R.b = 1) (hm : 1 < m) (d : Board) (p q : Cut Board) :
    (stat R k m).euler [p,q] d = testLog m * interaction p.val q.val := by
  simp only [delta_euler]
  simp only [stat,balance R k m hb hm]
  rw [← second_difference d]
  ring

lemma palette_scale (s : Finset E.G) (r : Cut ℝ) :
    (paint i j n (palette s r)).val = r.val • (paint i j n (palette s 1)).val := by
  have e : (palette s r).val = r.val • (palette s 1).val := by
    funext l
    rw [Pi.smul_apply,palette_val,palette_val,smul_eq_mul]
    split <;> simp
  change Twist.pair i j (ink E n (palette s r).val) =
    r.val • Twist.pair i j (ink E n (palette s 1).val)
  rw [e,map_smul,Twist.pair_smul]

#print axioms second_difference
#print axioms cost_mixed

def piece (i j : Bool) (n : ℕ) (s : Finset E.G) (r : Cut ℝ) :=
  paint i j n (palette s r)

lemma piece_one (g : E.G) (r : Cut ℝ) : piece i j n {g} r = strip i j n g r := by
  simp [piece,palette]; rfl

lemma piece_all (r : Cut ℝ) :
    piece i j n (Finset.univ : Finset E.G) r = ribbon i j n E r := by
  rw [piece,palette_full]; rfl

lemma piece_empty (r : Cut ℝ) : piece i j n (∅ : Finset E.G) r = 0 := by
  simp [piece,palette]

lemma piece_insert (s : Finset E.G) (g : E.G) (h : g ∉ s) (t : Cut ℝ) :
    piece i j n (insert g s) t = piece i j n s t + piece i j n {g} t := by
  simp only [piece,palette,Finset.sum_insert h,Finset.sum_singleton,map_add,add_comm]

def toll (i j : Bool) (n m : ℕ) (s : Finset E.G) (g : E.G) : ℝ :=
  testLog m * interaction (piece i j n {g} 1).val (piece i j n s 1).val

lemma aggregate (hb : R.b = 1) (hm : 1 < m)
    {V : Cut Pole} (paid : Paid E n i j V)
    (d : Board) (s : Finset E.G) (g : E.G) (h : g ∉ s) (t : Cut ℝ) :
    branchLen R k m d (piece i j n s t) + branchLen R k m d (piece i j n {g} t) ≤
      branchLen R k m d (piece i j n (insert g s) t) + toll i j n m s g * t.val^2 := by
  have hr : FrameRule (piece i j n {g} t) (piece i j n s t) (bar i V t) := by
    rw [piece_one]
    exact paid (c := fleck g t) (d := palette s t) (two_strip _ _ h t) (below_strip _ _ h t)
  rw [piece_insert s g h]
  apply (mixed_bound R k m d hr).trans
  rw [cost_mixed R k m hb hm]
  unfold toll piece
  rw [palette_scale _ t,palette_scale s t,interaction_smul,mul_assoc]

omit [NeZero m] in
lemma free_empty (d : Board) (t : Cut ℝ) :
    branchLen R k m d (piece i j n (∅ : Finset E.G) t) = 0 := by
  rw [piece_empty,branchLen]
  have h : SlotAcyclic (film R k m) [0] := SlotAcyclic.zero
  exact (congrArg ENNReal.toReal (elen_of_isZero (h d 0).isZero_homology)).trans ENNReal.toReal_zero

#print axioms aggregate

end Harbater.Window
