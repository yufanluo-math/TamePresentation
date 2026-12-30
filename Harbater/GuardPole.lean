module
public import Harbater.PinCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl

/-! Finite-support poles witnessing the local bounds simultaneously. -/
@[expose] public section
noncomputable section
namespace Harbater.Window
open Tame Real
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open Rx
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {E : Level} {n : ℕ} {d e : E.G → ℝ} {r : ℝ} {S : Support}
variable {V W : Pole}

lemma pin_le (hV : V.IsPin) (hW : W.IsPin) (lV : V.AtLevel E) (lW : W.AtLevel E)
    (h : ∀ w, V.down E w ≤ W.down E w) : V ≤ W := by
  rintro (x|z)
  · rw [← lV.down_res,← lW.down_res]
    exact h _
  · rw [hV z,hW z]

lemma pin_apart (hV : V.IsPin) (lV : V.AtLevel E) (lW : W.AtLevel E)
    (h : ∀ w, V.down E w = 0 ∨ W.down E w = 0) : apart V W := by
  apply Pole.apart_def.mpr
  rintro (x|z)
  · rw [← lV.down_res,← lW.down_res]
    exact h _
  · exact .inl (hV z)

def fund (S : Support) (n : ℕ) : Pole :=
  (4:ℝ) • Pole.H + ∑ p ∈ marks n S, charge n p • Pole.atBase (.finite (ratPlace p))

lemma fund_nn (S : Support) (hn : 0 < n) : 0 ≤ fund S n :=
  add_nonneg (smul_nonneg (by norm_num) Pole.H_nonneg)
    (Finset.sum_nonneg fun p _ => smul_nonneg
      (charge_pos (by positivity : (0:ℝ) < n) p).le (Pole.atBase_nonneg _))

lemma fund_pin (S : Support) (n : ℕ) : (fund S n).IsPin :=
  (Pole.isPin_H.smul _).add (Pole.IsPin.sum fun _ _ => (Pole.isPin_atBase _).smul _)

lemma fund_level (S : Support) (n : ℕ) (E : Level) : (fund S n).AtLevel E :=
  ((Pole.atLevel_H E).smul _).add
    (Pole.AtLevel.sum fun _ _ => (Pole.atLevel_atBase _ _).smul _)

lemma inf_value (S : Support) (n : ℕ) (w : IPlace E) :
    (fund S n).down E (.infinite w) = 4 := by
  have hh : (Place.infinite w).below ℚ = Place.infinite ratInf :=
    congrArg Place.infinite (Subsingleton.elim ..)
  simp [fund,Pole.H,Pole.down_atBase,hh]

lemma fin_value (S : Support) (n : ℕ) (w : FPlace E) :
    (fund S n).down E (.finite w) = if w.p ∈ marks n S then charge n w.p else 0 := by
  have hh : (Place.finite w).below ℚ = Place.finite (ratPlace w.p) :=
    congrArg Place.finite w.below_rat
  simp only [fund,Pole.H,Pole.down_add,Pole.down_smul,Pole.down_sum,Pole.down_atBase,hh,
    Place.finite.injEq,reduceCtorEq,ite_false,mul_zero,zero_add,mul_ite,mul_one]
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem w.p h]
    · simp
    · intro p _ he; exact ite_eq_right (show ratPlace w.p ≠ ratPlace p from Ne.symm he)
  next h =>
    apply Finset.sum_eq_zero
    intro p hp
    apply ite_eq_right
    exact fun he => h ((show w.p = p from he).symm ▸ hp)

lemma fund_width (S : Support) (n : ℕ) :
    (fund S n).width = 4 + ∑ p ∈ marks n S, charge n p := by simp [fund]

def prize (n : ℕ) {T : Finset Nat.Primes} : Option T → ℝ
  | none => 4
  | some p => charge n p.val

lemma prize_pos (hn : 0 < n) {T : Finset Nat.Primes} (p : Option T) : 0 < prize n p := by
  cases p with
  | none => norm_num [prize]
  | some p => exact charge_pos (by positivity) _

lemma at_point {p : Option (marks n S)} (w : Points E (marks n S) p) :
    (fund S n).down E w.val = prize n p := by
  rcases w with ⟨w,hw⟩
  cases w with
  | infinite w =>
    cases p
    · exact inf_value S n w
    · cases hw
  | finite w =>
    cases p with
    | none => cases hw
    | some p =>
      have h : w.p = p.val := Place.finite.inj ((congrArg Place.finite w.below_rat).symm.trans hw)
      change (fund S n).down E (.finite w) = _
      rw [fin_value,h,ite_eq_left p.property]
      rfl

lemma total_mass (E : Level) {T : Finset Nat.Primes} (p : Option T) :
    ∑ w : Points E T p, E.mass w.val = 1 := E.sum_mass_base _

lemma guard (hn : 0 < n) (adm : Funded E S n)
    (h : Two d e) (ha : 0 ≤ d) (hb : 0 ≤ e)
    (hr : 0 ≤ r) (hd : Below (d+e) r) (o : Bool) :
    GuardsAt E (ofSeam (tile E n d o)) (ofSeam (tile E n e o))
      ((r * gain n o) • fund S n) := by
  have hp := gain_pos n o
  refine ⟨smul_nonneg (by positivity) (fund_nn _ hn),(fund_pin _ _).smul _,
    (atLevel_ofSeam ..).mpr (tile_level _ _ _ _),(atLevel_ofSeam ..).mpr (tile_level _ _ _ _),
    (fund_level ..).smul _,?_⟩
  intro w
  rw [Pole.down_smul]
  cases w with
  | infinite w =>
    rw [inf_value]
    exact arch_cost hn h ha hb hr hd o w
  | finite w =>
    rw [fin_value]
    split
    · exact finite_cost hn adm h hr hd o w
    · rename_i hw
      exact (no_finite_cost adm h o w hw).trans_le bot_le

def omitAt (E : Level) (V : Pole) (w : Place E) := V - pt w (V.down E w)
lemma omit_pin (hV : V.IsPin) (w : Place E) : (omitAt E V w).IsPin :=
  hV.sub (pt_pin _ _)
lemma omit_level (hV : V.AtLevel E) (w : Place E) : (omitAt E V w).AtLevel E :=
  hV.sub (pt_level _ _)
lemma omit_value (V : Pole) (w v : Place E) :
    (omitAt E V w).down E v = if v = w then 0 else V.down E v := by
  unfold omitAt; rw [Pole.down_sub,pt_down]
  split
  next h => rw [h,sub_self]
  next => rw [sub_zero]
lemma omit_nn (h : 0 ≤ V) (hp : V.IsPin) (hl : V.AtLevel E) (w : Place E) :
    0 ≤ omitAt E V w := by
  apply pin_le Pole.IsPin.zero (omit_pin hp w) (Pole.AtLevel.zero _) (omit_level hl w)
  intro v; rw [Pole.down_zero,omit_value]; split
  · exact le_rfl
  · exact Pole.down_nonneg h _

lemma guard_omit (hn : 0 < n) (adm : Funded E S n)
    (h : Two d e) (ha : 0 ≤ d) (hb : 0 ≤ e)
    (hr : 0 ≤ r) (hd : Below (d+e) r) {w : Place E} (hs : Separate d e w) :
    GuardsAt E (ofSeam (tile E n d true)) (ofSeam (tile E n e true))
      (r • omitAt E (fund S n) w) := by
  have g := guard hn adm h ha hb hr hd true
  refine ⟨smul_nonneg hr (omit_nn (fund_nn _ hn) (fund_pin _ _) (fund_level ..) w),
    (omit_pin (fund_pin _ _) w).smul _,g.left,g.right,(omit_level (fund_level ..) w).smul _,?_⟩
  intro v
  rw [Pole.down_smul,omit_value]
  split
  next eq =>
    subst v
    exact (delete hs).trans_le bot_le
  next =>
    simpa only [Pole.down_smul,gain,ite_true,mul_one] using g.bound v

#print axioms guard
#print axioms guard_omit
end Harbater.Window
