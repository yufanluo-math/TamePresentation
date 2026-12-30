module
public import Harbater.Leg
public import Harbater.Face
public import Harbater.Transfer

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
variable {S : Support} {V : Cut Pole} {b c d : Paint E} {p t : Cut ℝ}
variable {s : Finset E.G} {r : Cut ℝ} {f g : s → ℚ} {a : ℚ}

variable {δ : ℚ}

def SpaciousFor (D : Pole × Pole) (i j : Bool) (E : Level) (n : ℕ) (B : ℝ) : Prop :=
  ∀ c : Paint E, Below c.val B → (picture D - (paint i j n c).val).Wide

abbrev Spacious (D : Pole × Pole) (i j : Bool) (E : Level) (n : ℕ) : Prop :=
  SpaciousFor D i j E n 1

def dest (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m] (D : Pole × Pole)
    (i j : Bool) (n : ℕ) (s : Finset E.G) (g : E.G) (r t : Cut ℝ) : Mask R k m D :=
  focus R k m D (paint i j n (palette s r)) ⊔ focus R k m D (strip i j n g (r+t))

lemma finish_slope {B : ℝ} (paid : Paid E n i j V) (space : SpaciousFor D i j E n B)
    (g : s) (hr' : r ≤ 1) (hr : (r + clipR δ).val ≤ B) (hd : 0 ≤ δ)
    (ha : 0 ≤ a) (ha' : a ≤ 1-δ) :
    focus R k m D (paint i j n (dye s r (face g a 1)) + bar i V (clipR ((1-a:ℚ):ℝ))) ≤
      dest R k m D i j n s g.val r (clipR δ) := by
  have hle : a ≤ 1 := by linarith
  have h : (δ:ℝ) ≤ 1-(a:ℝ) := by exact_mod_cast (show δ ≤ 1-a by linarith)
  have hn : 0 ≤ (δ:ℝ) := by exact_mod_cast hd
  let b := dye s r (face g a 1)
  let c := palette (s.erase g.val) (clipR ((1-(a:ℝ))*r.val))
  let d := fleck g.val (clipR δ)
  have z : c+b = palette s r := close_face g ha hle
  have z' : c+d+b = palette s r+d := by rw [← z]; ac_rfl
  have bo : Below (c.val+d.val) (clipR ((1-a:ℚ):ℝ)).val := by
    apply bound_fleck g.val (s.erase g.val) (Finset.notMem_erase _ _)
    · change max 0 _ ≤ max 0 _
      rw [Rat.cast_sub,Rat.cast_one]
      exact max_le_max le_rfl (mul_le_of_le_one_right (hn.trans h) hr')
    · change max 0 _ ≤ max 0 _
      rw [Rat.cast_sub,Rat.cast_one]
      exact max_le_max le_rfl h
  have sep : Two c.val d.val := separate_fleck _ _ (Finset.notMem_erase _ _) _ _
  have htot : Below (c+d+b).val B := by rw [z']; exact total_cap_for _ g.val hr
  have gu := paid (c := c) (d := d) (t := clipR ((1-a:ℚ):ℝ)) sep bo
  have l := focus_guard (R := R) (k := k) (m := m) gu (space _ htot)
  rw [z] at l
  apply l.trans
  refine sup_le_sup le_rfl (focus_anti (paint_mono ?_))
  change (fleck g.val) (r+clipR δ) ≤ d + b
  rw [map_add,add_comm]
  exact add_le_add le_rfl (dye_diag g)

#print axioms finish_slope

end Harbater.Window
