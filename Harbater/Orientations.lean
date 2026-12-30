module
public import Harbater.Double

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
variable {T : Finset Nat.Primes} {U' U'' : R.sat.C}
variable {ys : Tags R U m E T} {d : Option T → Cut ℝ}

open Real
variable {A : ℝ}

lemma pay_orientations (hb : R.b = 1) (hm : 1 < m)
    (cfg : ∀ i j, i ≠ j → Setup E i j n V W)
    (hA : 1 ≤ A) (ha : PlainMargin A) (hn : 0 < n)
    (hx : ∀ g, fits k refBox (xs g)) (hy : ∀ i, Ready k i V xs) :
    Probe.cost (P := R.sat) (fun a => Both k n (along xs a)) ≤
      ENNReal.ofReal (2*(A*(A+1)*exp (2*(n:ℝ))*testLog m)) := by
  have hA' : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hlog := testLog_pos m
  rw [two_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (Probe.cost_bind (fun a => Current k false true n 1 (along xs a)) ?_)
    (add_le_add (uniform_step hb hm (cfg false true (by decide)) hA ha hn hx (hy false)) le_rfl)
  intro T' a h
  refine le_trans (Probe.cost_mono ?_) (uniform_step hb hm (cfg true false (by decide)) hA ha hn
    (fun g => (hx g).pull a) ((hy true).pull a))
  intro T'' b h' i j ne
  rw [along_comp]
  cases i <;> cases j
  · exact (ne rfl).elim
  · exact h.pull b
  · exact h'
  · exact (ne rfl).elim

lemma pay_quiet (hb : R.b = 1) (hm : 1 < m)
    (cfg : ∀ i j, i ≠ j → Setup E i j n V W)
    (hA : 1 ≤ A) (ha : PlainMargin A) (hn : 0 < n)
    (grow : Grows R k m E n) (suf : Sufficient E V d) (ht : startDepth n ≤ d none)
    (hx : ∀ g, fits k refBox (xs g)) (hin : Inside k ys) (hs : Links xs ys) :
    Probe.cost (P := R.sat) (U := U) (fun a => ∀ w : IPlace E,
      R.q.up.read (R.B.up.pull a (ys none (atInfinity E T w)))) ≤
      ENNReal.ofReal ((2*(∑ p, (d p).val)+2*(A*(A+1)*exp (2*(n:ℝ))))*testLog m) := by
  have hA' : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hlog := testLog_pos m
  have hd : 0 ≤ ∑ p, (d p).val := Finset.sum_nonneg fun p _ => (d p).prop
  rw [add_mul,mul_assoc 2,mul_comm _ (testLog m),mul_assoc 2 (A*_ * _),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (Probe.cost_bind (fun a => Anchored k (moveTags ys a) d) ?_)
    (add_le_add (pay_anchors hb hm hin d) le_rfl)
  intro T' a ha'
  refine le_trans (Probe.cost_mono ?_) (pay_orientations hb hm cfg hA ha hn
    (fun g => (hx g).pull a) (prepared suf (hs.pull a) (hin.pull a) ha'))
  intro T'' b h w
  rw [Stone.pull_comp]
  exact quiet_arch hb hm grow ((hs.pull a).pull b) ((hin.pull a).pull b) h ht
    (depth_initial (ha'.pull (hin.pull a) b)) w

#print axioms pay_quiet

end Harbater.Window
