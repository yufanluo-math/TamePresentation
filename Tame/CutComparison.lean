module
public import Tame.ZeroCut
public import Tame.LocalGrade
public import Tame.TemplateTests

@[expose] public section

/-! Bounds for one fixed median cut and its translates, independent
of the number of scales in the tree. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real ProbabilityTheory
namespace Tame
noncomputable section

theorem cut_of_dist {L M : Type 1} [RankLat L] [RankLat M] {x y : F L}
    (hx : displ 0 x = gaussianReal 0 1) (hy : displ 0 y = gaussianReal 0 1)
    (hr : rate (F L) = 1) {r : L → M} (h : Grade 1 r) {ε : ℝ} (he : 0 < ε)
    (hd : dist (pushF r x) (pushF r y) ≤ ε ^ 2) :
    dist (r (cut x 0)) (r (cut y 0)) ≤ 2 * ε := by
  refine (cut_zero_dist hx hy hr h he).trans ?_
  rw [two_mul]
  exact add_le_add le_rfl ((div_le_iff₀ he).mpr (by rw [← sq];exact hd))

namespace Table.Packet
open Tame.Polar Tame.Switch Tame.Dyadic
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {V B : Type} [Fintype V] {w : V → ℝ}
  {u : Ops.Site w B} (T : TensorModel u)
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  (i j : t.I) (f : Mask t.H) (a : Fin N) (v : t.J)

def median (u : Ops.Site w B) (y : Reg (Positions l)) := cut (minusTest (u := u) y) 0

theorem signal (hl : 0 < l) :
    1/8 ≤ pair (indic (median u y)) (minusTest (u := u) y) :=
  median_credit (minus_law u hl y) (minus_zero y) u.normalized

theorem image_law (hl : 0 < l) (y : Reg (Positions l)) (e : Gate) :
    displ 0 (u.meter.act e (minusTest (u := u) y)) = gaussianReal 0 1 := by
  rw [Meter.act,marginal_gateAct,minus_law u hl]

include T in
theorem cuts_graded [NeZero N] (hl : 0 < l) (g : Mesh) {ε : ℝ} (he : 0 < ε)
    (h : let x := Q u (p.prod y hp) 1
         scaleOf l * (2*√(2*s.beta N l) + 2*g.w + 2*dist x (g.trim x)) ≤ ε ^ 2) :
    let G := g.grade (Q u (p.prod y hp) 1)
    dist (G.slice (median u y)) (G.slice (u.meter.action (tick hp a) (median u y))) ≤ 2*ε := by
  intro G
  have hg := cut_of_dist (minus_law u hl y) (image_law (u := u) hl y (tick hp a))
    u.normalized G.grade he
  rw [Meter.act,cut_gateAct] at hg
  apply hg
  unfold pushF
  change dist (push G.slice (minusTest (u := u) y) : F G.Parts)
    (push G.slice (u.meter.act (tick hp a) (minusTest (u := u) y))) ≤ _
  rw [minusTest,act_scale,G.grade.toPush.push_dil,G.grade.toPush.push_dil,dist_dil (scale_nn l)]
  exact (mul_le_mul_of_nonneg_left (graded T hp a hl g) (scale_nn l)).trans h

include T in
theorem cuts_corrected (hl : 0 < l) {ε : ℝ} (he : 0 < ε)
    (h : scaleOf l * (2 * √(log 2 + ξ * entropy l)) ≤ ε ^ 2) :
    dist (u.meter.action (raw hp i j f a v) (median u y))
      (u.meter.action (move hp i j f a v) (median u y)) ≤ 2*ε := by
  have hg := cut_of_dist (image_law (u := u) hl y (raw hp i j f a v))
    (image_law (u := u) hl y (move hp i j f a v)) u.normalized Embed.id.toGrade he
  simp only [pushF,Meter.act,cut_gateAct,id_eq] at hg
  apply hg
  rw [push_id (X := u.X),push_id (X := u.X),minusTest,gateAct_dil,gateAct_dil,dist_dil (scale_nn l)]
  exact (mul_le_mul_of_nonneg_left (correction_dist T hp i j f a v) (scale_nn l)).trans h

end Table.Packet
end
end Tame
