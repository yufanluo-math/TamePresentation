module
public import Harbater.LocalCuts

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

lemma bar_rescale {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bar i (bars V (clipR a)) (clipR b) = bar i V (clipR (a*b)) := by
  apply congrArg (mark i)
  apply Subtype.ext
  change (clipR b).val • (clipR a).val • V.val = (clipR (a*b)).val • V.val
  rw [clipR_val hb,clipR_val ha,clipR_val (mul_nonneg ha hb),smul_smul,mul_comm]

lemma scales_bar (hb : R.b = 1) (hm : 1 < m) (D : Pole × Pole)
    (i : Bool) (V : Cut Pole) {a : ℝ} (ha : 0 ≤ a) :
    LimitRead (fun t => focus R k m D (bar i V (clipR (a*t)))) := by
  refine (scales_pin (k := k) hb hm D i (bars V (clipR a))).of_level ?_
  intro t ht _
  rw [bar_rescale ha ht]

lemma bias_cast (d q : ℚ) : bias (d:ℝ) q = ↑(Cuts.clip d q) := by
  simp [bias,Cuts.clip]

lemma planes_transfer (hb : R.b = 1) (hm : 1 < m)
    (hij : i ≠ j) (paid : Paid E n i j V) (room : Room D i j E n V)
    (hr : r ≤ 1) (X : s → Mask R k m D) (Y : Mask R k m D)
    (hy : Y ≤ focus R k m D (bar i V (clipR 12)))
    (h : ∀ g l, Inherits (X g) Y (X l)) :
    (planes R k m hij paid room s hr).Transfer X := by
  intro g l d hd _ hx q hq hq'
  let C := planes R k m hij paid room s hr
  let F := fun (v : s → ℚ) (t : ℝ) => focus R k m D (paint i j n (wash (dye s r v) t))
  let A := fun t => F (face g 0 1) t ⊓ F (face g 1 0) (bias d t)
  let B := fun t => focus R k m D (bar i V (clipR (12*t)))
  have hF (v : s → ℚ) : LimitRead (F v) := scales_paint hb hm D hij n _
  have hA : LimitRead A := blend (hF _) (hF _) (by positivity)
  have hB : LimitRead B := scales_bar hb hm D i V (by norm_num)
  have hu : Y ≤ B 1 := by unfold B; rw [mul_one]; exact hy
  have z (v : s → ℚ) {u : ℚ} (hu : 0 ≤ u) :
      C.Z (atWeight v u) = F v u := by
    change focus R k m D (paint i j n (dye s r (atWeight v u))) = _
    rw [dye_scale hu]
  have eq (u : ℚ) (h₀ : 0 < u) (h₁ : u < 1) :
      C.V (face g (Cuts.clip d u) u) (12*(1-u)) = A u ⊔ B (1-u) := by
    have e : 0 ≤ Cuts.clip d u := le_max_left ..
    have e' : Cuts.clip d u ≤ 1 := max_le zero_le_one (by linarith)
    unfold Cuts.V A B
    rw [Readings.decompose C g h₀.le h₁.le e e',z _ h₀.le,z _ e,bias_cast]
    change _ ⊔ focus R k m D (bar i V (clipR ((12*(1-u):ℚ):ℝ))) = _
    push_cast
    rfl
  rw [eq q hq hq']
  refine sharp_split hb hm hA hB ?_ hu (h g l) (by positivity) (by exact_mod_cast hq'.le)
  intro u hu hu'
  rw [← eq u hu hu']
  exact hx u hu hu'

#print axioms planes_transfer

end Harbater.Window
