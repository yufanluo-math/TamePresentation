module
public import Harbater.Links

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

lemma wash_fleck (g : E.G) (a : ℝ) :
    wash (fleck g 1) a = fleck g (clipR a) := by
  apply Subtype.ext
  funext l
  change (clipR a).val * (fleck g 1).val l = _
  rw [fleck_val,fleck_val]
  split <;> simp

lemma scales_strip (hb : R.b = 1) (hm : 1 < m) (hij : i ≠ j) (n : ℕ) (g : E.G) :
    LimitRead (fun t => focus R k m refBox (strip i j n g (clipR t))) := by
  refine (scales_paint (k := k) hb hm refBox hij n (fleck g 1)).of_level ?_
  intro t _ _
  rw [wash_fleck]; rfl

@[simp] lemma clip_one : clipR 1 = 1 := Subtype.ext (max_eq_right zero_le_one)

lemma clip_half : clipR (1/2) = half := Subtype.ext (max_eq_right (by norm_num))

lemma clip_halve (t : Cut ℝ) : clipR (t.val * (1-1/2)) = halve t := by
  apply Subtype.ext
  change _ = t.val/2
  rw [clipR_val (mul_nonneg t.prop (by norm_num))]; ring

lemma clip_val (t : Cut ℝ) : clipR t.val = t := Subtype.ext (max_eq_right t.prop)

lemma halves (hb : R.b = 1) (hm : 1 < m) (hij : i ≠ j)
    (hs : Links xs ys) (hin : Inside k ys)
    (hx : Current k i j n 1 xs) (hy : Deep k ys t) (w : IPlace E) (g : E.G) :
    spanLabel k refBox (ys none (atInfinity E T w)) ≤
      focus R k m refBox (strip i j n g half) ⊔
      focus R k m refBox (pinOn i (.infinite (g⁻¹ • w)) (halve t)) := by
  let u := atInfinity E T (g⁻¹ • w)
  let v := atInfinity E T w
  have link : Inherits (spanLabel k refBox (xs g))
      (spanLabel k refBox (ys none u)) (spanLabel k refBox (ys none v)) :=
    fun _ h f e => combine h (hx g).1 (hin _ u) (hin _ v) f e (hs.arch_eq w g)
  have z := simple hb hm (scales_strip (k := k) hb hm hij n g)
    (scales_bar (k := k) hb hm refBox i (point (.infinite (g⁻¹ • w))) t.prop)
    (X := spanLabel k refBox (xs g)) (Y := spanLabel k refBox (ys none u))
    (by rw [clip_one]; exact (hx g).2)
    (by rw [mul_one,clip_val]; exact hy i _)
    link (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [clip_half,clip_halve] at z
  exact z

#print axioms halves

end Harbater.Window
