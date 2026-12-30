module
public import Harbater.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs

/-! The two orientations of a colour profile. The Boolean value true means
that the guard is evaluated on the leaf axis. -/
@[expose] public section
noncomputable section
namespace Harbater.Window
open MeasureTheory Real
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable (E : Level) (n : ℕ)

def ink : (E.G → ℝ) →ₗ[ℝ] Seam where
  toFun d := band E n (fun g => d g⁻¹)
  map_add' _ _ := Seam.ext fun _ => add_mul _ _ _
  map_smul' _ _ := Seam.ext fun _ => mul_assoc _ _ _

variable (d : E.G → ℝ)

@[simp] lemma ink_eval (z : TimeAxis) : ink E n d z = d (E.res z.g)⁻¹ * u n z.t := rfl

lemma ink_level : (ink E n d).AtLevel E := level E n _
lemma ink_compact : (ink E n d).Compact := compact E n _

lemma ink_nn (hd : 0 ≤ d) : 0 ≤ ink E n d :=
  fun _ => mul_nonneg (hd _) (u_nonneg ..)

lemma ink_mono : Monotone (ink E n) := by
  intro a b hab z
  exact mul_le_mul_of_nonneg_right (hab _) (u_nonneg ..)

lemma ink_plain : ink E n 1 = band E n 1 := rfl

lemma mu (hn : 0 < n) : (ink E n 1).mu = 4 := by
  unfold Profile.mu
  simp only [ink_eval, Pi.one_apply, one_mul]
  exact (Profile.integral_comp_of_mp TimeType.measurePreserving_t
    (u_int n).aestronglyMeasurable).trans (u_mass hn)

def kstar (n : ℕ) : ℝ := 4 * exp (4+n)
lemma kstar_pos : 0 < kstar n := by unfold kstar; positivity
lemma kstar_ge : 4 ≤ kstar n := by
  exact le_mul_of_one_le_right (by norm_num) (one_le_exp_iff.mpr (by positivity))

lemma nu (hn : 0 < n) : (ink E n 1).nu ≤ kstar n := by
  unfold Profile.nu
  simp only [ink_eval,Pi.one_apply,one_mul]
  exact (Profile.integral_comp_of_mp TimeType.measurePreserving_t
    (weighted_int n).aestronglyMeasurable).trans_le (weighted_le hn)

def tile (o : Bool) : Profile :=
  if o then (ink E n d).toProfile.transpose else (ink E n d).toProfile

def color (o : Bool) (g : E.G) : E.G := if o then g else g⁻¹
def time (o : Bool) (t : ℝ) := if o then -t else t
def amp (o : Bool) (t : ℝ) := if o then exp (-t) else (1:ℝ)
def gain (n : ℕ) (o : Bool) := if o then 1 else exp (4+n)
def budget (n : ℕ) (o : Bool) := if o then 4 else kstar n

lemma gain_pos (o : Bool) : 0 < gain n o := by unfold gain; split <;> positivity
lemma budget_pos (o : Bool) : 0 < budget n o := by
  cases o
  · exact kstar_pos _
  · exact (by norm_num : (0:ℝ) < 4)

lemma tile_level (o : Bool) : (tile E n d o).AtLevel E := by
  cases o
  · exact ink_level E n d
  · exact (ink_level E n d).transpose

lemma tile_down (o : Bool) (x : E.Time) :
    (tile E n d o).down E x =
      amp o x.t * (d (color E o x.g) * u n (time o x.t)) := by
  obtain ⟨x,rfl⟩ := E.surjective_resTime x
  rw [(tile_level E n d o).down_resTime]
  cases o <;> simp [tile,amp,color,time,TimeType.R,Real.exp_neg]

lemma tile_live {x : E.Time} {o : Bool} (h : 0 < (tile E n d o).down E x) :
    d (color E o x.g) ≠ 0 ∧ u n (time o x.t) ≠ 0 := by
  rw [tile_down] at h
  exact mul_ne_zero_iff.mp (right_ne_zero_of_mul h.ne')

lemma radius_bound (n : ℕ) (o : Bool) (t : ℝ) :
    exp t * (amp o t * u n (time o t)) ≤ gain n o * (8 / n) := by
  cases o
  · simp only [time,amp,gain,Bool.false_eq_true,ite_false,one_mul]
    by_cases h : u n t = 0
    · rw [h,mul_zero]; positivity
    exact mul_le_mul (exp_le_exp.mpr (u_live h).2.le) (u_le ..) (u_nonneg ..) (exp_nonneg _)
  · simp only [time,amp,gain,ite_true,one_mul,← mul_assoc,← exp_add,add_neg_cancel,exp_zero]
    exact u_le .. 

def flux (n : ℕ) (o : Bool) (t : ℝ) := exp t * (amp o t * u n (time o t))

lemma flux_eq (t : ℝ) : flux n true t = u n (-t) := by
  simp only [flux,time,amp,ite_true,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

lemma flux_int (o : Bool) : Integrable (flux n o) := by
  cases o
  · rw [show flux n false = weighted n from funext fun t => by simp [flux,amp,time,weighted]]
    exact weighted_int n
  · rw [funext (flux_eq n)]
    exact (u_int n).comp_neg

lemma flux_nonneg (o : Bool) (t : ℝ) : 0 ≤ flux n o t := by
  unfold flux amp
  exact mul_nonneg (exp_nonneg _) (mul_nonneg (by split <;> positivity) (u_nonneg ..))

lemma flux_budget (hn : 0 < n) (o : Bool) : ∫ t, flux n o t ≤ budget n o := by
  cases o
  · simpa [flux,amp,time,weighted,budget,kstar] using weighted_le hn
  · rw [funext (flux_eq n),integral_neg_eq_self,u_mass hn]
    exact le_rfl

end Harbater.Window
