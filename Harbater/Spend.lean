module
public import Harbater.Expense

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

structure Setup (E : Level) (i j : Bool) (n : ℕ) (V : Cut Pole) (W : Place E → Cut Pole) : Prop where
  diff : i ≠ j
  paid : Paid E n i j V
  avoid : Avoid E n i j W
  full : ∀ w, W w + atom V w = V
  pin : V.val.IsPin
  atE : V.val.AtLevel E
  ne : (feet V E).Nonempty

def Ready (k : Bool ↪ ℝ) (i : Bool) (V : Cut Pole) (xs : E.G → R.B.up.L U (cyc m)) :=
  ∀ w ∈ feet V E, Via k refBox i V xs w

lemma Ready.pull (hy : Ready k i V xs) {U' : R.sat.C} (a : U' ⟶ U) :
    Ready k i V (along xs a) := fun w hw => (hy w hw).pull a

def debit (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]
    (i j : Bool) (n : ℕ) (V : Cut Pole) (r t x : Cut ℝ) (s : Finset E.G) : ℝ :=
  branchLen R k m (workBox i V t x - (ribbon i j n E r).val) (piece i j n s t)

variable (hb : R.b = 1) (hm : 1 < m) (cfg : Setup E i j n V W)
include hb hm cfg

lemma spend_one (hr : r+clipR δ ≤ 1) (hd : 0 < δ) (l : ℕ) (hl : ((l:ℚ)+1)*δ = 1)
    (hx : Current k i j n r xs) (hy : Ready k i V xs)
    (x : Cut ℝ) (g : E.G) :
    Probe.cost (P := R.sat) (fun a => spanLabel k refBox (R.B.up.pull a (xs g)) ≤
      focus R k m refBox (strip i j n g (r+clipR δ))) ≤
      ENNReal.ofReal (debit R k m i j n V r (clipR δ) x {g}) := by
  let u := clipR δ
  let D₁ := nextBox refBox i V u
  have up := next_le refBox i V u
  have hd' := descend hb hm cfg.diff cfg.paid cfg.avoid cfg.full cfg.pin cfg.atE cfg.ne
    hr hd l hl hx hy g
  have a := expense (fits_mono up (hx g).1) hd'
    (focus R k m D₁ (strip i j n g (r+u)))
  have b := a.trans ((step_defect g).trans
    (work_increase (R := R) (k := k) (m := m) (V := V) cfg.diff n g u x _))
  rw [debit,piece_one,branchLen,ENNReal.ofReal_toReal (branchLen_finite R k m _ _)]
  refine (Probe.cost_mono ?_).trans b
  intro T f he
  rw [← strip_pull cfg.diff g up (next_eq ..),← push_le_iff_le_pull,span_up up ((hx g).1.pull f)]
  exact he

#print axioms spend_one

lemma spend_step (hr : r+clipR δ ≤ 1) (hd : 0 < δ) (l : ℕ) (hl : ((l:ℚ)+1)*δ = 1)
    (hx : Current k i j n r xs) (hy : Ready k i V xs) (x : Cut ℝ) :
    Probe.cost (P := R.sat) (fun a => Current k i j n (r+clipR δ) (along xs a)) ≤
      ENNReal.ofReal (∑ g : E.G, debit R k m i j n V r (clipR δ) x {g}) := by
  let q (g : E.G) {T : R.sat.C} (a : T ⟶ U) :=
    spanLabel k refBox (R.B.up.pull a (xs g)) ≤ focus R k m refBox (strip i j n g (r+clipR δ))
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun g : E.G => debit R k m i j n V r (clipR δ) x {g})
    (fun _ _ => branchLen_nn R k m _ _)]
  refine le_trans (Probe.cost_mono ?_) (pay_many q Finset.univ _ ?_ ?_)
  · intro T a ha g
    exact ⟨(hx g).1.pull a,ha g (Finset.mem_univ g)⟩
  · intro g _ T a ha T' b
    unfold q
    rw [Stone.pull_comp]
    exact (span_falls ((hx g).1.pull a) b).trans ha
  · intro g _ T a
    have e := spend_one hb hm cfg hr hd l hl (hx.pull a) (hy.pull a) x g
    simpa only [q,Stone.pull_comp,along] using e

#print axioms spend_step

end Harbater.Window
