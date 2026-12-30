module
public import Harbater.FibreStep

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
variable {δ : ℚ} {D' : Pole × Pole}
variable {xs : E.G → R.B.up.L U (cyc m)} {W : Place E → Cut Pole}

def rest (i j : Bool) (n : ℕ) (g : E.G) (r : Cut ℝ) :=
  paint i j n (palette (Finset.univ.erase g) r)

lemma restore (i j : Bool) (n : ℕ) (g : E.G) (r : Cut ℝ) :
    rest i j n g r + strip i j n g r = ribbon i j n E r := by
  change paint i j n (palette _ r) + paint i j n (fleck g r) = paint i j n (solid E r)
  rw [← map_add,← palette_full]
  exact congrArg (paint i j n) (Finset.sum_erase_add _ (fun a => fleck a r) (Finset.mem_univ g))

lemma rest_rule (paid : Paid E n i j V) (g : E.G) (hr : r ≤ 1) (ht : t ≤ 1) :
    FrameRule (rest i j n g r) (strip i j n g t) (bar i V 1) :=
  paid (separate_fleck g _ (Finset.notMem_erase _ _) r t)
    (bound_fleck g _ (Finset.notMem_erase _ _) hr ht)

def coreZone (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]
    (D : Pole × Pole) (i j : Bool) (n : ℕ) (g : E.G) (r t : Cut ℝ) :=
  view R k m D (Slot.zone (film R k m) (picture D) (strip i j n g r)
    (rest i j n g r) (strip i j n g t))

lemma core_bound (g : E.G) :
    focus R k m D (ribbon i j n E r) ⊔ focus R k m D (strip i j n g (r+t)) ≤
      coreZone R k m D i j n g r t := by
  rw [← restore i j n g r,add_comm r t,map_add (strip i j n g)]
  unfold focus coreZone
  rw [← (view R k m D).map_sup]
  exact (view R k m D).monotone (Slot.pair_zone ..)

def residue (X : Mask R k m D) (i j : Bool) (n : ℕ) (g : E.G) (r t : Cut ℝ) :=
  Slot.obs (film R k m) (picture D) (strip i j n g r) (rest i j n g r)
    (strip i j n g t) ((view R k m D).symm X)

abbrev dies (X : Mask R k m D) (i j : Bool) (n : ℕ) (g : E.G) (r t : Cut ℝ)
    (u : Cut Board) :=
  Slot.Killed (H := Slot.corner (film R k m) (rest i j n g r) (strip i j n g t))
    (residue X i j n g r t) u

lemma dies_iff {X : Mask R k m D} (g : E.G) (t : Cut ℝ)
    (hx : X ≤ focus R k m D (strip i j n g r))
    (up : D ≤ D') {u : Cut Board} (hu : picture D + u.val = picture D') :
    dies X i j n g r t u ↔
    push ((R.pairSheet k m).incl up) X ≤ coreZone R k m D' i j n g r t := by
  have hz := (view R k m D).symm.monotone hx
  rw [focus,OrderIso.symm_apply_apply] at hz
  have : Mono ((H0 (film R k m)).map (backStep (picture D') (strip i j n g r))) :=
    (film_good R k m).mono_H0 _
  rw [dies,residue,Slot.kill_zone hz hu (faceLe up),coreZone,
    ← (view R k m D').le_iff_le,← view_push,OrderIso.apply_symm_apply]

#print axioms dies_iff

end Harbater.Window
