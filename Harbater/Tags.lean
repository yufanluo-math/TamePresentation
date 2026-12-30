module
public import Harbater.PinSize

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

section Indexed

lemma pay_univ {P : Probe} {O : P.C} {I : Type*} [Fintype I]
    (q : I → {O' : P.C} → (O' ⟶ O) → Prop) (c : I → ℝ)
    (nc : ∀ i, 0 ≤ c i)
    (stable : ∀ i, ∀ {O'} (a : O' ⟶ O), q i a → ∀ {O''} (b : O'' ⟶ O'), q i (b ≫ a))
    (pay : ∀ i, ∀ {O'} (a : O' ⟶ O), Probe.cost (fun b => q i (b ≫ a)) ≤ ENNReal.ofReal (c i)) :
    Probe.cost (fun a => ∀ i, q i a) ≤ ENNReal.ofReal (∑ i, c i) := by
  rw [ENNReal.ofReal_sum_of_nonneg (f := c) (fun i _ => nc i)]
  simpa only [Finset.mem_univ,forall_const] using
    pay_many q Finset.univ (fun i => ENNReal.ofReal (c i))
      (fun i _ => stable i) (fun i _ => pay i)

end Indexed

abbrev Tags (R : Realization) (U : R.sat.C) (m : ℕ) (E : Level) (T : Finset Nat.Primes) :=
  ∀ p, Points E T p → R.B.up.L U (cyc m)

variable {ys : Tags R U m E T} {d : Option T → Cut ℝ}

def moveTags (ys : Tags R U m E T) (a : U' ⟶ U) : Tags R U' m E T :=
  fun p w => R.B.up.pull a (ys p w)

omit [NeZero m] [R.World] in
@[simp] lemma moveTags_comp (ys : Tags R U m E T) (a : U' ⟶ U) (b : U'' ⟶ U') :
    moveTags ys (b ≫ a) = moveTags (moveTags ys a) b := by
  funext p w; simp [moveTags]

def Inside (k : Bool ↪ ℝ) (ys : Tags R U m E T) :=
  ∀ p w, fits k refBox (ys p w)

def Anchored (k : Bool ↪ ℝ) (ys : Tags R U m E T) (d : Option T → Cut ℝ) :=
  ∀ i : Bool, ∀ p, ∀ w : Points E T p,
    spanLabel k refBox (ys p w) ≤ focus R k m refBox (pinOn i w.val (d p))

omit [NeZero m] [R.World] in
lemma Inside.pull (h : Inside k ys) (a : U' ⟶ U) : Inside k (moveTags ys a) :=
  fun p w => (h p w).pull a

lemma Anchored.pull (h : Anchored k ys d) (hin : Inside k ys) (a : U' ⟶ U) :
    Anchored k (moveTags ys a) d :=
  fun i p w => (span_falls (hin p w) a).trans (h i p w)

lemma pay_at (hb : R.b = 1) (hm : 1 < m)
    (hin : Inside k ys) (d : Option T → Cut ℝ) (i : Bool) (p : Option T) :
    Probe.cost (P := R.sat) (U := U) (fun a => ∀ w : Points E T p,
      spanLabel k refBox (R.B.up.pull a (ys p w)) ≤
        focus R k m refBox (pinOn i w.val (d p))) ≤
      ENNReal.ofReal (testLog m * (d p).val) := by
  let c (w : Points E T p) := testLog m * ((d p).val * E.mass w.val)
  have total : ∑ w, c w = testLog m * (d p).val := by
    simp only [c,← Finset.mul_sum,total_mass,mul_one]
  rw [← total]
  apply pay_univ (c := c)
  · exact fun w => mul_nonneg (testLog_pos _).le (mul_nonneg (d p).prop (E.mass_pos _).le)
  · intro w T' a ha T'' b
    rw [Stone.pull_comp]
    exact (span_falls ((hin p w).pull a) b).trans ha
  intro w T' a
  simpa only [Stone.pull_comp,c] using
    (expense ((hin p w).pull a) le_top _).trans (cost_pin hb hm i w.val (d p))

#print axioms pay_at

def AnchoredOn (k : Bool ↪ ℝ) (ys : Tags R U m E T) (d : Option T → Cut ℝ) (i : Bool) :=
  ∀ p, ∀ w : Points E T p,
    spanLabel k refBox (ys p w) ≤ focus R k m refBox (pinOn i w.val (d p))

lemma pay_side (hb : R.b = 1) (hm : 1 < m)
    (hin : Inside k ys) (d : Option T → Cut ℝ) (i : Bool) :
    Probe.cost (P := R.sat) (U := U) (fun a => AnchoredOn k (moveTags ys a) d i) ≤
      ENNReal.ofReal (testLog m * ∑ p, (d p).val) := by
  rw [Finset.mul_sum]
  unfold AnchoredOn
  apply pay_univ
  · exact fun p => mul_nonneg (testLog_pos _).le (d p).prop
  · intro p T' a ha T'' b w
    rw [moveTags_comp]
    exact (span_falls (hin.pull a p w) b).trans (ha w)
  intro p T' a
  simpa only [moveTags_comp,moveTags,Stone.pull_comp] using pay_at hb hm (hin.pull a) d i p

lemma pay_anchors (hb : R.b = 1) (hm : 1 < m)
    (hin : Inside k ys) (d : Option T → Cut ℝ) :
    Probe.cost (P := R.sat) (U := U) (fun a => Anchored k (moveTags ys a) d) ≤
      ENNReal.ofReal (2 * (testLog m * ∑ p, (d p).val)) := by
  let c (_ : Bool) := testLog m * ∑ p, (d p).val
  have z : ∑ i, c i = 2 * (testLog m * ∑ p, (d p).val) := by simp [c,two_mul]
  rw [← z]
  unfold Anchored
  apply pay_univ (c := c)
  · exact fun _ => mul_nonneg (testLog_pos _).le (Finset.sum_nonneg fun p _ => (d p).prop)
  · intro i T' a ha T'' b p w
    rw [moveTags_comp]
    exact (span_falls (hin.pull a p w) b).trans (ha p w)
  intro i T' a
  simpa only [moveTags_comp,AnchoredOn,c] using pay_side hb hm (hin.pull a) d i

#print axioms pay_anchors

end Harbater.Window
