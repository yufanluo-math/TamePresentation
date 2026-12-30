module
public import Harbater.Zone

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

lemma kill_fibre (hb : R.b = 1) (hm : 1 < m) (hij : i ≠ j)
    (paid : Paid E n i j V) (avo : Avoid E n i j W) (w : Place E)
    (full : W w + atom V w = V) (g : E.G)
    (hr : r+clipR δ ≤ 1) (hd : 0 < δ) (l : ℕ) (hl : ((l:ℚ)+1)*δ = 1)
    (hx : Current k i j n r xs) (hy : Via k refBox i V xs w)
    (hn : SlotNonneg (film R k m) [rest i j n g r,strip i j n g (clipR δ)]) :
    dies (spanLabel k refBox (xs g)) i j n g r (clipR δ)
      (bar i V (clipR δ) + bar i (W w) (clipR 12 + 1)) := by
  obtain ⟨x,hx'⟩ := ample hij E n V
  apply kill_pads (film_good R k m) hn x
  intro a b
  let D := nextBox (padBox a b x) i (W w) (clipR 12)
  let D₁ := nextBox D i V (clipR δ)
  let D₂ := nextBox D₁ i (W w) 1
  have rise : nextBox refBox i (W w) (clipR 12) ≤ D := add_le_add_left (pad_le a b x) _
  have up : refBox ≤ D₂ := le_trans ((next_le ..).trans rise)
    ((next_le D i V (clipR δ)).trans (next_le D₁ i (W w) 1))
  have eq : picture refBox +
      (bar i V (clipR δ) + bar i (W w) (clipR 12 + 1) + pads a b x).val =
      picture D₂ := by
    dsimp only [D₂,D₁,D]
    rw [← next_eq,← next_eq,← next_eq,← pad_eq,map_add (bar i (W w))]
    change _ + ((_ + (_ + _)) + _) = _
    abel
  have step := fibre_step hb hm hij paid avo w full g hr hd l hl hx hy rise
    (fun d h => hx' a b d ((next_le ..).trans h))
  apply (dies_iff _ _ (hx g).2 up eq).mpr
  rw [span_up up (hx g).1]
  exact step.trans (core_bound g)

theorem descend (hb : R.b = 1) (hm : 1 < m) (hij : i ≠ j)
    (paid : Paid E n i j V) (avo : Avoid E n i j W)
    (full : ∀ w, W w + atom V w = V)
    (hp : V.val.IsPin) (he : V.val.AtLevel E) (ne : (feet V E).Nonempty)
    (hr : r+clipR δ ≤ 1) (hd : 0 < δ) (l : ℕ) (hl : ((l:ℚ)+1)*δ = 1)
    (hx : Current k i j n r xs) (hy : ∀ w ∈ feet V E, Via k refBox i V xs w)
    (g : E.G) :
    spanLabel k (nextBox refBox i V (clipR δ)) (xs g) ≤
      coreZone R k m (nextBox refBox i V (clipR δ)) i j n g r (clipR δ) := by
  have ht : clipR δ ≤ 1 := le_trans (le_add_of_nonneg_left (show (0:Cut ℝ) ≤ r from bot_le)) hr
  have hr' : r ≤ 1 := le_trans (le_add_of_nonneg_right (show (0:Cut ℝ) ≤ clipR δ from bot_le)) hr
  have f := film_good R k m
  have hn := (f.pair (rest_rule paid g hr' ht)).ge
  have up := next_le refBox i V (clipR δ)
  rw [← span_up up (hx g).1,← dies_iff g (clipR δ) (hx g).2 up (next_eq ..)]
  exact kill_atoms f hn full hp he ne i (clipR 12+1)
    (fun w hw => kill_fibre hb hm hij paid avo w (full w) g hr hd l hl hx (hy w hw) hn)

#print axioms descend

end Harbater.Window
