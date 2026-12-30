module
public import Harbater.Encode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Exists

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

def allot (n : ℕ) (T : Finset Nat.Primes) : Option T → Cut ℝ
  | none => startDepth n
  | some p => clipR (12 * charge n p.val)

lemma allot_sum (hn : 0 < n) (T : Finset Nat.Primes) :
    2 * (∑ p, (allot n T p).val) =
      2 * (startDepth n).val + ∑ p ∈ T, 24 * charge n p := by
  rw [Fintype.sum_option, mul_add, Finset.mul_sum]
  congr 1
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr (by simp)
  intro p _
  have h := charge_pos (Nat.cast_pos.mpr hn) p.val
  change 2 * (clipR (12*charge n p.val)).val = 24*charge n p.val
  rw [clipR_val (by positivity : 0 ≤ 12*charge n p.val)]
  ring

lemma sufficient_allot (hn : 0 < n) (S : Support) (E : Level) :
    Sufficient E (well S hn) (allot n (marks n S)) := by
  intro w hw
  rw [feet_iff] at hw
  change (fund S n).down E w ≠ 0 at hw
  cases w with
  | infinite w =>
    refine ⟨none,atInfinity E _ w,rfl,?_⟩
    change 12 * (fund S n).down E (.infinite w) ≤ 16*(8+(archFee n).val)
    rw [inf_value]
    linarith [(archFee n).prop]
  | finite w =>
    rw [fin_value] at hw
    split at hw
    next hp =>
      refine ⟨some ⟨w.p,hp⟩,atPrime E _ w hp,rfl,?_⟩
      change 12 * (fund S n).down E (.finite w) ≤ (clipR (12*charge n w.p)).val
      have h := charge_pos (Nat.cast_pos.mpr hn) w.p
      rw [fin_value,ite_eq_left hp,clipR_val (by positivity : 0 ≤ 12*charge n w.p)]
    next => exact (hw rfl).elim

lemma feet_well (hn : 0 < n) (S : Support) (E : Level) : (feet (well S hn) E).Nonempty := by
  let w : IPlace E := Classical.ofNonempty
  refine ⟨.infinite w,(feet_iff _ _).mpr ?_⟩
  change (fund S n).down E (.infinite w) ≠ 0
  rw [inf_value]
  norm_num

lemma setup_at (hn : 0 < n) (adm : Funded E S n) (i j : Bool) (hij : i ≠ j) :
    Setup E i j n (well S hn) (except S hn) :=
  ⟨hij,fee hn adm hij,avoid hn adm hij,split_well_atom S hn,fund_pin S n,fund_level S n E,
    feet_well hn S E⟩

def multiplier (A : ℝ) := 2 * (16*(8+4*exp 4) + A*(A+1))

lemma allot_upper (hn : 0 < n) (A : ℝ) (T : Finset Nat.Primes) :
    2*(∑ p, (allot n T p).val)+2*(A*(A+1)*exp (2*(n:ℝ))) ≤
    multiplier A * exp (2*(n:ℝ)) + ∑ p ∈ T, 24*charge n p := by
  rw [allot_sum hn]
  have h : (1:ℝ) ≤ exp (2*(n:ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  have h' := Real.exp_le_exp.mpr (by linarith : (n:ℝ) ≤ 2*(n:ℝ))
  have u := mul_le_mul_of_nonneg_left h' (exp_pos 4).le
  change 2 * (16*(8+4*exp (4+n))) + _ + _ ≤ _
  rw [Real.exp_add]
  unfold multiplier
  linarith

#print axioms allot_upper
#print axioms setup_at

lemma multiplier_nn (hA : 1 ≤ A) : 0 ≤ multiplier A := by
  have h : 0 < A := lt_of_lt_of_le zero_lt_one hA
  unfold multiplier
  positivity

def axes : Bool ↪ ℝ where
  toFun i := if i then 1 else 0
  inj' := by intro i j; cases i <;> cases j <;> simp

lemma realized (hA : 1 ≤ A) (ha : PlainMargin A) (hn : 0 < n)
    (cfg : ∀ i j, i ≠ j → Setup E i j n V W)
    (grow : ∀ (R : Realization) [R.World] (m : ℕ) [NeZero m], Grows R axes m E n)
    (suf : Sufficient E V (allot n T))
    {G C : Type} [Group G] [Finite G] [Nontrivial G] [Finite C] [Nonempty C]
    (z : Labels E.G G C (Points E T)) :
    log (Nat.card C) ≤ (multiplier A * exp (2*(n:ℝ)) + ∑ p ∈ T, 24*charge n p) *
      log (Nat.card G) := by
  obtain ⟨R,world,hb⟩ := Realization.exists_world 1 zero_lt_one
  let : R.World := world
  let m := Nat.card G
  have hm : 1 < m := Finite.one_lt_card
  let : NeZero m := ⟨by omega⟩
  obtain ⟨e⟩ : Nonempty (G ≃ (cyc m)) := Finite.card_eq.mp (Nat.card_zmod m).symm
  have h := entropy_labels z e hb hm cfg hA ha hn (grow R m) suf le_rfl
  have u := h.trans (mul_le_mul_of_nonneg_right (allot_upper hn A T) (testLog_pos m).le)
  rw [testLog,max_eq_left (show 2 ≤ m from hm)] at u
  exact u

#print axioms realized

end Harbater.Window
