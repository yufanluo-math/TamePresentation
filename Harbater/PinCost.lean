module
public import Harbater.LocalCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site

/-! The isolated archimedean pin. -/
@[expose] public section
noncomputable section
namespace Harbater.Window
open MeasureTheory Real Tame
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open Guard GuardImpl Rx
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {E : Level} {n : ℕ} {d : E.G → ℝ} {b a : ℝ} {g : E.G}

def pt (w : Place E) (b : ℝ) := b • (Cell.place E w).pole
lemma pt_nn (w : Place E) (h : 0 ≤ b) : 0 ≤ pt w b :=
  smul_nonneg h (Cell.pole_nonneg _)
@[simp] lemma pt_pin (w : Place E) (b : ℝ) : (pt w b).IsPin :=
  (Cell.isPin_place E w).smul _
@[simp] lemma pt_level (w : Place E) (b : ℝ) : (pt w b).AtLevel E :=
  (Cell.atLevel (Cell.place E w)).smul _

@[simp] lemma pt_down (w v : Place E) (b : ℝ) :
    (pt w b).down E v = if v = w then b else 0 := by
  simp [pt,Pole.down_place]

lemma pt_down_le (w v : Place E) (h : 0 ≤ b) : (pt w b).down E v ≤ b := by
  rw [pt_down]; split <;> first | assumption | exact le_rfl

lemma pt_match {w v : Place E} (h : 0 < (pt w b).down E v) : v = w := by
  rw [pt_down] at h
  by_contra he
  simp [he] at h

@[simp] lemma pt_width (w : Place E) (r : ℝ) : (pt w r).width = r * E.mass w := by
  simp [pt,Cell.mass]

lemma pt_plus (w : Place E) (s t : ℝ) : pt w (s+t) = pt w s + pt w t := add_smul .. 
lemma pt_smul (w : Place E) (s t : ℝ) : s • pt w t = pt w (s*t) := smul_smul .. 

lemma up_cost (hn : 0 < n) (ha : 0 ≤ d) (hd : Below d (1/2)) (hb : 0 ≤ b)
    (v : Place E) (w : IPlace E) :
    cost E (.infinite w) (ofSeam (tile E n d true)) (ofX (pt v b)) ≤
      ENNReal.ofReal (8 + 2 * exp (-4) * b) := by
  have hn' : (0:ℝ) < n := by positivity
  have hT : (-4:ℝ) < -4 + log 2 := lt_add_of_pos_right _ (log_pos (by norm_num))
  refine (cost_arch_span_pin (a:= -4 - n) (b:= -4) (T:=-4+log 2) (S:=b)
      (Y:=(1/2)*(gain n true*(8/n))) (by linarith) hT (tile_nn true ha)
      (by have := gain_pos n true; positivity) ?_ (tile_bound true (by norm_num) hd)
      (fun _ => pt_down_le _ _ hb)).trans_eq ?_
  · intro x hx
    have h := tile_span true x hx
    change -4 - (n:ℝ) < x.t ∧ x.t < -4 - (n:ℝ) + n at h
    exact ⟨h.1.le,by linarith⟩
  apply congrArg ENNReal.ofReal
  rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2),
    show (-4:ℝ) - (-4 + log 2) = -log 2 by ring,exp_neg (log 2),exp_log (by norm_num : (0:ℝ) < 2)]
  simp only [gain,ite_true]
  field_simp
  ring

lemma guard_one (hn : 0 < n) (ha : 0 ≤ d) (hd : Below d (1/2)) (hb : 0 ≤ b)
    (hs : ∀ l, d l ≠ 0 → l = g) (v : IPlace E)
    (hcost : 8 + 2 * exp (-4) * b ≤ a) :
    GuardsAt E (ofSeam (tile E n d true)) (ofX (pt (g • Place.infinite v) b))
      (pt (Place.infinite v) a) := by
  have ha' : 0 ≤ a := (show 0 ≤ 8 + 2 * exp (-4) * b by positivity).trans hcost
  refine ⟨pt_nn _ ha',pt_pin _ _,(atLevel_ofSeam ..).mpr (tile_level _ _ _ _),
    (atLevel_ofX ..).mpr (pt_level _ _),pt_level _ _,?_⟩
  intro w
  have key {x : E.Time} (ht : 0 < (tile E n d true).down E x)
      (hp : 0 < (pt (g • Place.infinite v) b).down E (x.g • w)) :
      w = .infinite v := by
    have he : x.g = g := hs _ (tile_live E n d ht).1
    have e := pt_match hp
    rw [he] at e
    exact (MulAction.injective g) e
  by_cases h : w = .infinite v
  · subst w
    rw [pt_down,ite_eq_left rfl]
    exact (up_cost hn ha hd hb _ _).trans (ENNReal.ofReal_le_ofReal hcost)
  · cases w with
    | finite w =>
      apply cost_fin_pin_le
      intro x ht hp; exact (h (key ht hp)).elim
    | infinite w =>
      apply cost_arch_pin_le
      intro x ht hp; exact (h (key ht hp)).elim

lemma pin_double (hn : 0 < n) (ha : 0 ≤ d) (hd : Below d (1/2))
    (hs : ∀ l, d l ≠ 0 → l = g) (v : IPlace E) {K : ℝ} (hK : 0 ≤ K)
    (hdepth : 16*(8+K) ≤ a) :
    Guards (ofSeam (tile E n d true)) (ofX (pt (g • Place.infinite v) (2*a+K)))
      (pt (Place.infinite v) (a/2)) :=
  (guard_one hn ha hd (by linarith) hs v (amplification a K hK hdepth)).guards

#print axioms pin_double
end Harbater.Window
