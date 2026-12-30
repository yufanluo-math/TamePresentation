module
public import Harbater.Spend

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

open Real
variable {M : ℕ}

def deltaQ (M : ℕ) : ℚ := 1 / (M:ℚ)
def sliceN (M a : ℕ) : Cut ℝ := clipR ((a:ℝ)/M)

lemma sliceN_val (M a : ℕ) : (sliceN M a).val = (a:ℝ)/M :=
  clipR_val (by positivity)

lemma sliceN_zero (M : ℕ) : sliceN M 0 = 0 := by
  apply Subtype.ext; rw [sliceN_val,Nat.cast_zero,zero_div]; rfl

lemma sliceN_end (h : 0 < M) : sliceN M M = 1 := by
  apply Subtype.ext; rw [sliceN_val,div_self (by positivity : (M:ℝ) ≠ 0)]; rfl

lemma delta_val (M : ℕ) : (clipR (deltaQ M)).val = 1 / (M:ℝ) := by
  unfold deltaQ
  push_cast
  exact clipR_val (by positivity)

lemma sliceN_succ (M a : ℕ) : sliceN M (a+1) = sliceN M a + clipR (deltaQ M) := by
  apply Subtype.ext
  change _ = (sliceN M a).val + (clipR (deltaQ M)).val
  rw [sliceN_val,sliceN_val,delta_val,Nat.cast_succ,add_div]

lemma sliceN_le {a : ℕ} (ha : a ≤ M) (hm : 0 < M) : sliceN M a ≤ 1 := by
  change (sliceN M a).val ≤ 1
  rw [sliceN_val]
  exact (div_le_one (by positivity : (0:ℝ) < M)).mpr (by exact_mod_cast ha)

lemma delta_bound (V : Cut Pole) (h : V.val.width < M) (hm : 0 < M) :
    (clipR (deltaQ M)).val * V.val.width ≤ 1 := by
  rw [delta_val,one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ) < M),mul_one]
  exact h.le

lemma fit_start (h : ∀ g, fits k refBox (xs g)) : Current k i j n 0 xs := by
  intro g
  refine ⟨h g,?_⟩
  rw [map_zero,focus_zero]
  exact le_top

def stagePrice (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]
    (i j : Bool) (n : ℕ) (V : Cut Pole) (M : ℕ) (x : Cut ℝ)
    (a : ℕ) (s : Finset E.G) :=
  debit R k m i j n V (sliceN M a) (clipR (deltaQ M)) x s

lemma stage_nn (x : Cut ℝ) (a : ℕ) (s : Finset E.G) :
    0 ≤ stagePrice R k m i j n V M x a s := ENNReal.toReal_nonneg

lemma spend_mesh (hb : R.b = 1) (hm : 1 < m) (cfg : Setup E i j n V W)
    (hx : ∀ g, fits k refBox (xs g)) (hy : Ready k i V xs)
    (hM : 0 < M) (x : Cut ℝ) :
    Probe.cost (P := R.sat) (fun a => Current k i j n 1 (along xs a)) ≤
      ENNReal.ofReal (∑ l ∈ Finset.range M, ∑ g : E.G,
        stagePrice R k m i j n V M x l {g}) := by
  let c (l : ℕ) := ∑ g : E.G, stagePrice R k m i j n V M x l {g}
  have nc (l : ℕ) : 0 ≤ c l := Finset.sum_nonneg fun _ _ => stage_nn _ _ _
  have hd : 0 < deltaQ M := by unfold deltaQ; positivity
  have e : (((M-1:ℕ):ℚ)+1)*deltaQ M = 1 := by
    rw [Nat.cast_sub hM,Nat.cast_one,sub_add_cancel,deltaQ]
    field_simp
  have step : ∀ l ≤ M, Probe.cost (P := R.sat)
      (fun a => Current k i j n (sliceN M l) (along xs a)) ≤
        ENNReal.ofReal (∑ b ∈ Finset.range l, c b) := by
    intro l
    induction l with
    | zero =>
      intro _
      rw [sliceN_zero,Finset.sum_range_zero,ENNReal.ofReal_zero]
      apply le_of_eq
      exact cost_now ((fit_start hx).pull _)
    | succ l ih =>
      intro hl
      have hr := sliceN_le hl hM
      rw [sliceN_succ] at hr
      rw [sliceN_succ,Finset.sum_range_succ,
        ENNReal.ofReal_add (Finset.sum_nonneg (fun l _ => nc l)) (nc l)]
      refine le_trans (Probe.cost_bind (fun a => Current k i j n (sliceN M l) (along xs a)) ?_)
        (add_le_add (ih (by omega)) le_rfl)
      intro T a h
      simpa only [along_comp,c,stagePrice] using spend_step hb hm cfg hr hd (M-1) e h (hy.pull a) x
  simpa only [sliceN_end hM] using step M le_rfl

#print axioms spend_mesh

end Harbater.Window
