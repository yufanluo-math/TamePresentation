module
public import Harbater.Mesh
public import Harbater.Price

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
variable {M : ℕ} {A : ℝ}

def capacityAt (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]
    (i j : Bool) (n : ℕ) (V : Cut Pole) (M : ℕ) (x : Cut ℝ)
    (E : Level) (a : ℕ) :=
  mass0 R k m (workBox i V (clipR (deltaQ M)) x - (ribbon i j n E (sliceN M a)).val)

def margin (A : ℝ) (n : ℕ) := clipR (A * exp n - 1)

lemma capacity_zero (hb : R.b = 1) (hm : 1 < m) (hA : 1 ≤ A)
    (i j : Bool) (n : ℕ) (E : Level) (hV : V.val.width < M) (hM : 0 < M) :
    capacityAt R k m i j n V M (margin A n) E 0 ≤ A*(A+1)*exp (2*(n:ℝ)) * testLog m := by
  rw [capacityAt,sliceN_zero,map_zero,show (0 : Cut Board).val = 0 from rfl,sub_zero]
  exact work_max hb hm hA n i (delta_bound V hV hM)

lemma full_step (hij : i ≠ j) (hA : 1 ≤ A) (ha : PlainMargin A)
    (hn : 0 < n) (hM : 0 < M) {l : ℕ} (hl : l < M) :
    stagePrice R k m i j n V M (margin A n) l (Finset.univ : Finset E.G) =
    capacityAt R k m i j n V M (margin A n) E l -
    capacityAt R k m i j n V M (margin A n) E (l+1) := by
  have hw := ha E n hn (sliceN M (l+1)) (sliceN_le hl hM) i j hij _
    (work_reach hA i j V (clipR (deltaQ M)) n)
  have he : (ribbon i j n E (sliceN M (l+1))).val =
      (ribbon i j n E (sliceN M l)).val + (ribbon i j n E (clipR (deltaQ M))).val := by
    rw [sliceN_succ,map_add]; rfl
  rw [he,sub_add_eq_sub_sub] at hw
  unfold stagePrice debit capacityAt margin
  rw [piece_all,he,sub_add_eq_sub_sub,wide_price R k m _ hw]

theorem uniform_step (hb : R.b = 1) (hm : 1 < m) (cfg : Setup E i j n V W)
    (hA : 1 ≤ A) (ha : PlainMargin A) (hn : 0 < n)
    (hx : ∀ g, fits k refBox (xs g)) (hy : Ready k i V xs) :
    Probe.cost (P := R.sat) (fun a => Current k i j n 1 (along xs a)) ≤
      ENNReal.ofReal (A*(A+1)*exp (2*(n:ℝ))*testLog m) := by
  let c := Probe.cost (P := R.sat) (fun a => Current k i j n 1 (along xs a))
  have fin : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (spend_mesh hb hm cfg hx hy (by decide : 0 < 1) 0)
  obtain ⟨N,hN⟩ := exists_nat_gt V.val.width
  refine (ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
  refine meshLimit (I := E.G) (toll i j n m) Finset.univ N _ _ ?_
  intro M hM
  have z := Nat.zero_lt_of_lt hM
  have hv := hN.trans (Nat.cast_lt.mpr hM)
  refine ⟨stagePrice R k m i j n V M (margin A n),capacityAt R k m i j n V M (margin A n) E,
    ENNReal.toReal_le_of_le_ofReal ?_ (spend_mesh hb hm cfg hx hy z _),
    capacity_zero hb hm hA i j n E hv z,ENNReal.toReal_nonneg,?_⟩
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => stage_nn _ _ _
  intro l hl
  refine ⟨free_empty R k m _ _,full_step cfg.diff hA ha hn z hl,?_⟩
  intro s _ g _ hg
  unfold stagePrice debit
  rw [← delta_val M]
  exact aggregate R k m hb hm cfg.paid _ s g hg _

#print axioms uniform_step

end Harbater.Window
