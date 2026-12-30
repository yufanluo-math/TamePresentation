module
public import Harbater.Halves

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

def Grows (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m] (E : Level) (n : ℕ) : Prop :=
  ∀ (i j : Bool), i ≠ j → ∀ (w : IPlace E) (a : Cut ℝ), startDepth n ≤ a →
    ∀ X : Mask R k m refBox,
      (∀ g : E.G, X ≤ focus R k m refBox (strip i j n g half) ⊔
        focus R k m refBox (pinOn i (.infinite (g⁻¹ • w)) (halve a))) →
      X ≤ focus R k m refBox (pinOn j (.infinite w) (a+a))

lemma boost_d {C : Type*} [Category* C] [Abelian C] {A : ChDiagram Board C}
    (hn : 0 < n) (adm : Funded E S n) (hij : i ≠ j) (f : Good A)
    (w : IPlace E) {a : Cut ℝ} (ha : startDepth n ≤ a)
    {D : Board} (e : D = unitBox) {X : Subobject ((H0 A).obj D)}
    (hx : ∀ g : E.G, X ≤ incImage (H0 A) D (strip i j n g half) ⊔
      incImage (H0 A) D (pinOn i (.infinite (g⁻¹ • w)) (halve a))) :
    X ≤ incImage (H0 A) D (pinOn j (.infinite w) (a+a)) := by
  subst D; exact boost hn adm hij f w ha hx

lemma grows (hn : 0 < n) (adm : Funded E S n) : Grows R k m E n := by
  intro i j hij w t ht X hx
  rw [focus,← (view R k m refBox).symm.le_iff_le,OrderIso.symm_apply_apply]
  apply boost_d hn adm hij (film_good R k m) w ht ref_pic
  intro g
  have h := (view R k m refBox).symm.monotone (hx g)
  rw [OrderIso.map_sup,focus,focus,OrderIso.symm_apply_apply,OrderIso.symm_apply_apply] at h
  exact h

lemma double_depth (hb : R.b = 1) (hm : 1 < m) (grow : Grows R k m E n)
    (hs : Links xs ys) (hin : Inside k ys) (hx : Both k n xs)
    (ht : startDepth n ≤ t) (hy : Deep k ys t) : Deep k ys (t+t) := by
  intro j w
  have ne : (!j) ≠ j := by cases j <;> decide
  exact grow (!j) j ne w t ht _ (halves hb hm ne hs hin (hx _ _ ne) hy w)

lemma unbounded_depth (hb : R.b = 1) (hm : 1 < m) (grow : Grows R k m E n)
    (hs : Links xs ys) (hin : Inside k ys) (hx : Both k n xs)
    (ht : startDepth n ≤ t) (hy : Deep k ys t) (l : ℕ) :
    ∃ a : Cut ℝ, t ≤ a ∧ (l:ℝ)*t.val ≤ a.val ∧ Deep k ys a := by
  induction l with
  | zero => exact ⟨t,le_rfl,by simp,hy⟩
  | succ l ih =>
    obtain ⟨a,ha,hl,h⟩ := ih
    refine ⟨a+a,ha.trans (le_add_of_nonneg_right bot_le),?_,
      double_depth hb hm grow hs hin hx (ht.trans ha) h⟩
    change _ ≤ a.val + a.val
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add hl ha

#print axioms grows
#print axioms unbounded_depth

lemma depth_pos (n : ℕ) : 0 < (startDepth n).val := by
  change (0:ℝ) < 16*(8+(archFee n).val)
  have := (archFee n).prop
  positivity

omit [R.World] in
lemma quiet_of_bot {x : R.B.up.L U (cyc m)} (hx : fits k D x)
    (h : spanLabel k D x ≤ ⊥) : R.q.up.read x := by
  have a := (span_le hx).mp h
  unfold occurs showMask Realization.labelChart at a
  rw [OrderIso.map_bot,push_bot,Subobject.part_bot,RAb.Part.bot_apply,Privacy.cls_eq_zero] at a
  exact a

lemma quiet_arch (hb : R.b = 1) (hm : 1 < m) (grow : Grows R k m E n)
    (hs : Links xs ys) (hin : Inside k ys) (hx : Both k n xs)
    (ht : startDepth n ≤ t) (hy : Deep k ys t) (w : IPlace E) :
    R.q.up.read (ys none (atInfinity E T w)) := by
  have ht' : 0 < t.val := (depth_pos n).trans_le ht
  have μ := E.mass_pos (.infinite w)
  obtain ⟨l,hl⟩ := exists_nat_gt (1 / (t.val * E.mass (.infinite w)))
  obtain ⟨a,_,ha,h⟩ := unbounded_depth hb hm grow hs hin hx ht hy l
  have h' : 1 ≤ a.val * E.mass (.infinite w) := by
    have z := (div_lt_iff₀ (mul_pos ht' μ)).mp hl
    rw [← mul_assoc] at z
    exact z.le.trans (mul_le_mul_of_nonneg_right ha μ.le)
  have l := h false w
  rw [pin_zero hb hm false _ h'] at l
  exact quiet_of_bot (hin _ _) l

#print axioms quiet_arch

end Harbater.Window
