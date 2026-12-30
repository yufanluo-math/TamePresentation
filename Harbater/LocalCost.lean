module
public import Harbater.Edges
public import Harbater.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardImpl.FinImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardImpl.ArchImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

/-! The two-colour tests, including the zero-cost places. -/
@[expose] public section
noncomputable section
namespace Harbater.Window
open MeasureTheory Real Tame
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open Guard GuardImpl Rx
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {E : Level} {n : ℕ} {d e : E.G → ℝ} {r : ℝ} {S : Support}

def Two (d e : E.G → ℝ) : Prop := ∀ g, d g = 0 ∨ e g = 0
def Below (d : E.G → ℝ) (r : ℝ) : Prop := ∀ g, d g ≤ r

def lo (n : ℕ) (o : Bool) : ℝ := if o then -4-n else 4

lemma on_band {o : Bool} {t : ℝ} (h : u n (time o t) ≠ 0) :
    lo n o < t ∧ t < lo n o + n := by
  have k := u_live h
  cases o <;> simp only [lo,time,Bool.false_eq_true,ite_false,ite_true] at * <;>
    constructor <;> linarith

lemma tile_eval (o : Bool) (z : TimeAxis) :
    tile E n d o z = amp o z.t * (d (color E o (E.res z.g)) * u n (time o z.t)) :=
  ((tile_level E n d o).down_resTime z).symm.trans (tile_down E n d o (E.resTime z))

lemma tile_nn (o : Bool) (hd : 0 ≤ d) : 0 ≤ tile E n d o := by
  intro z
  rw [Profile.zero_apply,tile_eval]
  exact mul_nonneg (by unfold amp; split <;> positivity) (mul_nonneg (hd _) (u_nonneg ..))

lemma tile_add (o : Bool) : tile E n d o + tile E n e o = tile E n (d+e) o := by
  ext z
  simp only [Profile.add_apply,tile_eval,Pi.add_apply,add_mul,mul_add]

lemma tile_span (o : Bool) (z : TimeAxis) (h : 0 < tile E n d o z) :
    lo n o < z.t ∧ z.t < lo n o + n := by
  rw [tile_eval] at h
  exact on_band (right_ne_zero_of_mul (right_ne_zero_of_mul h.ne'))

lemma tile_bound (o : Bool) (hr : 0 ≤ r) (hd : Below d r) (z : TimeAxis) :
    z.R * tile E n d o z ≤ r * (gain n o * (8/n)) := by
  rw [tile_eval,TimeType.R]
  apply le_trans _ (mul_le_mul_of_nonneg_left (radius_bound n o z.t) hr)
  rw [show exp z.t * (amp o z.t * (d (color E o (E.res z.g)) * u n (time o z.t))) =
    d (color E o (E.res z.g)) * (exp z.t * (amp o z.t * u n (time o z.t))) by ring]
  exact mul_le_mul_of_nonneg_right (hd _) (flux_nonneg ..)

lemma distinct (o : Bool) (h : Two d e) (x y : E.Time)
    (hx : 0 < (tile E n d o).down E x) (hy : 0 < (tile E n e o).down E y) : x.g ≠ y.g := by
  intro he
  have ha := (tile_live E n d hx).1
  rw [he] at ha
  exact (tile_live E n e hy).1 ((h _).resolve_left ha)

def due (E : Level) (n : ℕ) (d e : E.G → ℝ) (o : Bool) (w : Place E) :=
  cost E w (ofSeam (tile E n d o)) (ofSeam (tile E n e o))

/-- The time interval absorbs all fixed wild upper breaks when it is long
enough. The second clause concerns only primes outside the marked set. -/
structure Funded (E : Level) (S : Support) (n : ℕ) : Prop where
  bound : ∀ w : FPlace E, ∃ b : ℝ, 0 ≤ b ∧
    (b = 0 ∨ (1+b)*period w ≤ n) ∧ ∀ u : ℝ, b < u → w.upper ℚ u = ⊥
  absent : ∀ w : FPlace E, w.p ∉ marks n S →
    w.inertiaOver ℚ = ⊥ ∧ (n:ℝ) < log w.p.val

lemma funded_Q (h : Admissible ℚ S E) (n : ℕ) : Funded E S n :=
  ⟨fun w => ⟨0,le_rfl,.inl rfl,fun _ hu => no_wild h w hu⟩,unmarked S h n⟩

lemma finite_cost (hn : 0 < n) (adm : Funded E S n)
    (h : Two d e) (hr : 0 ≤ r) (hd : Below (d+e) r) (o : Bool) (w : FPlace E) :
    due E n d e o (.finite w) ≤ ENNReal.ofReal (r * gain n o * charge n w.p) := by
  let Y := r * (gain n o * (8/n))
  have hp := gain_pos n o
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hn' : 0 < (n:ℝ) := by positivity
  obtain ⟨b,hb,hs,hu⟩ := adm.bound w
  have aux (m : ℕ) (hsize : (n:ℝ) ≤ m * period w) :
      due E n d e o (.finite w) ≤ ENNReal.ofReal (Y * (m + b) * period w) := by
    have bound : ∀ z : TimeAxis, z.R * (tile E n d o + tile E n e o) z ≤ Y := by
      rw [tile_add]
      exact tile_bound o hr hd
    apply cost_fin_of_base_upper (w:=w) hb hY bound
    · apply base_yw bound
      intro x y hx hy
      rw [tile_add] at hx hy
      linarith only [hsize,(tile_span o x hx).1,(tile_span o y hy).2]
    · intro x y hx hy _ v hv
      by_contra! hi
      rw [hu v hi,Subgroup.mem_bot,inv_mul_eq_one] at hv
      exact distinct o h x y hx hy hv
  change _ ≤ ENNReal.ofReal (r * gain n o * (if period w ≤ n then 16 else 8 * period w / n))
  split
  next hw =>
    obtain ⟨m,hm,hm'⟩ := choose_count w hn'.le
    refine (aux m hm.le).trans (ENNReal.ofReal_le_ofReal ?_)
    have hz : (1+b)*period w ≤ n := hs.elim (fun e => by rw [e,add_zero,one_mul]; exact hw) id
    have hu' : ((m:ℝ)+b)*period w ≤ 2*n := by linarith only [hm',hz]
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hu' hY).trans_eq ?_
    unfold Y; field_simp; ring
  next hw =>
    refine (aux 1 (by push_cast; linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    have e := hs.resolve_right fun h' => hw
      ((le_mul_of_one_le_left (period_pos w).le (le_add_of_nonneg_right hb)).trans h')
    rw [e]
    unfold Y; push_cast; exact le_of_eq (by ring)

lemma no_finite_cost (adm : Funded E S n)
    (h : Two d e) (o : Bool) (w : FPlace E) (hw : w.p ∉ marks n S) :
    due E n d e o (.finite w) = 0 := by
  obtain ⟨hi,hl⟩ := adm.absent w hw
  change (n:ℝ) < period w at hl
  apply cost_fin_zero
  intro x y hx hy hxy
  have a := on_band (tile_live E n d hx).2
  have b := on_band (tile_live E n e hy).2
  have ht := hxy.t_eq (by rw [abs_lt]; constructor <;> linarith)
  have hk := (sameOrbit_iff_of_eq ht).mp hxy
  rw [hi,Subgroup.mem_bot,inv_mul_eq_one] at hk
  exact distinct o h x y hx hy hk

/-- Integration along either ray uses the mass of the profile. -/
lemma ray_cost (hn : 0 < n) (hr : 0 ≤ r) (hd : Below (d+e) r)
    (o : Bool) (g : E.G) :
    RayBound g (ofSeam (tile E n d o) + ofSeam (tile E n e o)) 0 (r * gain n o * 4) := by
  have ub : (∫ t, r * flux n o t) ≤ r * gain n o * 4 := by
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (flux_budget n hn o) hr).trans_eq ?_
    cases o <;> simp [budget,gain,kstar]
    ring
  refine (rayBound_of_real ((flux_int n o).const_mul r)
    (fun t => mul_nonneg hr (flux_nonneg n o t)) ?_).mono ub
  intro t _
  change (tile E n d o + tile E n e o).down E ⟨t,g⟩ ≤ _
  rw [tile_add,tile_down,sub_zero,abs_of_pos (exp_pos _),exp_neg,
    ← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hd (color E o g)) (flux_nonneg n o t))
  simp only [flux]
  exact le_of_eq (by ring)

lemma arch_cost (hn : 0 < n) (h : Two d e) (_ha : 0 ≤ d) (_hb : 0 ≤ e)
    (hr : 0 ≤ r) (hd : Below (d+e) r) (o : Bool) (w : IPlace E) :
    due E n d e o (.infinite w) ≤ ENNReal.ofReal (r * gain n o * 4) := by
  apply cost_arch_seams_le
  intro x y _ hx hy
  have ne := distinct o h x y hx hy
  apply archTest_le _ _ (z:=0)
  · rw [coord,coord,ite_eq_left rfl,ite_eq_right ne.symm]
    exact Set.mem_uIoo_of_gt (neg_neg_of_pos (exp_pos _)) (exp_pos _)
  apply eval_seam (ray_cost hn hr hd o x.g) _ (show
    (r * gain n o * 4 + r * gain n o * 4)/2 ≤ r * gain n o * 4 by linarith)
  rw [neg_zero]
  exact ray_cost hn hr hd o _

def Separate (d e : E.G → ℝ) (w : Place E) : Prop :=
  ∀ g l, d g ≠ 0 → e l ≠ 0 → g • w ≠ l • w

lemma delete {w : Place E} (h : Separate d e w) :
    due E n d e true w = 0 := by
  cases w with
  | finite w =>
    apply cost_fin_zero
    intro x y hx hy ho
    exact h x.g y.g (tile_live E n d hx).1 (tile_live E n e hy).1 ho.place'
  | infinite w =>
    apply cost_arch_zero
    intro x y hx hy he
    exact h x.g y.g (tile_live E n d hx).1 (tile_live E n e hy).1
      (congrArg Place.infinite he)

#print axioms finite_cost
#print axioms arch_cost
end Harbater.Window
