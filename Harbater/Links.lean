module
public import Harbater.Tags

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

structure Links (xs : E.G → R.B.up.L U (cyc m)) (ys : Tags R U m E T) : Prop where
  local_eq : ∀ p (w : Points E T p) (g l : E.G), g • w.val = l • w.val →
    ∀ u v, xs g u = xs g v → ys p w u = ys p w v → xs l u = xs l v
  arch_eq : ∀ (w : IPlace E) (g : E.G) u v, xs g u = xs g v →
    ys none (atInfinity E T (g⁻¹ • w)) u = ys none (atInfinity E T (g⁻¹ • w)) v →
    ys none (atInfinity E T w) u = ys none (atInfinity E T w) v

omit [NeZero m] [R.World] in
lemma Links.pull (h : Links xs ys) (a : U' ⟶ U) : Links (along xs a) (moveTags ys a) where
  local_eq p w g l he u v := h.local_eq p w g l he (R.B.up.fwd a u) (R.B.up.fwd a v)
  arch_eq w g u v := h.arch_eq w g (R.B.up.fwd a u) (R.B.up.fwd a v)

def Sufficient (E : Level) (V : Cut Pole) (d : Option T → Cut ℝ) : Prop :=
  ∀ w ∈ feet V E, ∃ p, ∃ v : Points E T p, v.val = w ∧ 12 * V.val.down E w ≤ (d p).val

lemma prepared (suf : Sufficient E V d) (h : Links xs ys)
    (hin : Inside k ys) (ha : Anchored k ys d) (i : Bool) : Ready k i V xs := by
  intro w hw
  obtain ⟨p,v,rfl,hv⟩ := suf w hw
  refine ⟨ys p v,hin p v,(ha i p v).trans ?_,h.local_eq p v⟩
  apply focus_anti
  change mark i (bars (atom V v.val) (clipR 12)) ≤ mark i (bars (point v.val) (d p))
  apply mark_mono
  change (clipR 12).val • pt v.val (V.val.down E v.val) ≤
    (d p).val • (Cell.place E v.val).pole
  rw [clipR_val (by norm_num : (0:ℝ) ≤ 12),pt_smul]
  exact smul_le_smul_of_nonneg_right hv (Cell.pole_nonneg _)

def Deep (k : Bool ↪ ℝ) (ys : Tags R U m E T) (a : Cut ℝ) : Prop :=
  ∀ (i : Bool) (w : IPlace E), spanLabel k refBox (ys none (atInfinity E T w)) ≤
    focus R k m refBox (pinOn i (.infinite w) a)

lemma depth_initial (ha : Anchored k ys d) : Deep k ys (d none) :=
  fun i w => ha i none (atInfinity E T w)

def Both (k : Bool ↪ ℝ) (n : ℕ) (xs : E.G → R.B.up.L U (cyc m)) :=
  ∀ i j, i ≠ j → Current k i j n 1 xs

lemma Both.pull (h : Both k n xs) (a : U' ⟶ U) : Both k n (along xs a) :=
  fun i j he => (h i j he).pull a

#print axioms prepared

end Harbater.Window
