module
public import Harbater.DescendImage
public import Harbater.FunctionTransfer
public import Harbater.UniformRoom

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


variable {s : Finset E.G} {r : Cut ℝ} {M : ℕ}

lemma spacious_of_room {B : ℝ} (a : RoomFor D i j E n V B) :
    SpaciousFor D i j E n B := by
  intro c hc
  simpa using a c hc 0 (by norm_num)

/-- The final cut can extend beyond unit thickness. It is enough to use
the width estimate for coefficient two in the enlarged rectangle. -/
theorem increment (hb : R.b = 1) (hm : 1 < m) (hij : i ≠ j)
    (paid : Paid E n i j V) (room : Room D i j E n V)
    (hM : 0 < M)
    (big : RoomFor (nextBox D i V (clipR (deltaQ M))) i j E n V 2)
    (hr : r ≤ 1)
    (x : s → R.B.up.L U (cyc m)) (y : R.B.up.L U (cyc m))
    (fy : fits k D y) (fx : ∀ g, fits k D (x g))
    (hy : spanLabel k D y ≤ focus R k m D (bar i V (clipR 12)))
    (hx : ∀ g : s, spanLabel k D (x g) ≤ focus R k m D (strip i j n g.val r))
    (hs : ∀ g e, Determined (x g) y (x e)) (g : s) :
    let t := clipR (deltaQ M)
    let D' := nextBox D i V t
    spanLabel k D' (x g) ≤
      focus R k m D' (paint i j n (palette s r)) ⊔
      focus R k m D' (strip i j n g.val (r+t)) := by
  obtain ⟨hd,he⟩ := on_mesh hM
  have cap : (r + clipR (deltaQ M)).val ≤ 2 := by
    change r.val + (clipR (deltaQ M)).val ≤ 2
    rw [delta_val]
    have h₁ : r.val ≤ 1 := hr
    have h₂ : (1:ℝ) / M ≤ 1 :=
      (div_le_one (by positivity : (0:ℝ) < M)).mpr (by exact_mod_cast hM)
    linarith
  have u := next_le D i V (clipR (deltaQ M))
  have h := synchronize hb hm hij paid room (spacious_of_room big)
    hr cap hd (M-1) he u (next_eq ..) (fun a => spanLabel k D (x a)) _ hy hx
    (fun a b => inherited (fx a) fy (hs a b)) g
  rw [span_up u (fx g)] at h
  exact h

#print axioms increment

end Harbater.Window
