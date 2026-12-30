module
public import Tame.Column

@[expose] public section

/-! Exact coincidence at a common time implies the desired stabilizer.
This also fixes the order of the two group elements in the quotient. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv
namespace Tame.Column
open Tame.Switch
noncomputable section

variable {G P Z A X : Type*} [Group G] [Flags X]
  {V F : Type} [Fintype V] {w : V → ℝ}

theorem difference_fixed (m : Meter X) {W : X} (q : Reg (P × Z)) (e : G →* Perm Z)
    (b c : P → G) (h : m.act (turn q (e ∘ b))⁻¹ W = m.act (turn q (e ∘ c))⁻¹ W) :
    m.act (turn q (e ∘ (b * c⁻¹))) W = W := by
  have hp : e ∘ (b * c⁻¹) = (e ∘ b) * (e ∘ c)⁻¹ := by
    funext x
    simp
  rw [hp,map_mul,map_inv,Meter.act,gateAct_mul]
  exact (congrArg (m.act (turn q (e ∘ b))) h.symm).trans (gateAct_inv_cancel ..)

theorem extend_read (m : Meter X) (q : Reg (P × Z)) (e : G →* Perm Z)
    (a : P → A) (b : P → G) (ha : Balanced (fun i => (a (q i).1,(q i).2))) :
    m.read (extend q e a b) = m.act (turn q (e ∘ b))⁻¹
      (cadd (m.read (fun i => a (q i).1)) (m.read (fun i => (q i).2))) := by
  have hr := m.read_gate ha (turn q (e ∘ b))
  rw [m.read_prod (r := fun i => a (q i).1) (s := fun i => (q i).2) ha] at hr
  simp only [turn_apply,Function.comp_apply] at hr
  exact hr

variable [FlagTheory.{1}] {u : Ops.Site w F} (T : TensorModel u)
  {p : Reg P} {x : V → P → A} {z : Reg Z}
  (d : Disjoint p.bits z.bits) (hx : ∀ v, Balanced (fun i => x v (p i))) (e : G →* Perm Z)

def endpoint (b : P → G) : u.X :=
  T.phi (fun v => u.meter.read (extend (p.prod z d) e (x v) b))

include hx in
theorem endpoint_eq (b : P → G) :
    endpoint T (x := x) d e b = u.meter.act (turn (p.prod z d) (e ∘ b))⁻¹
      (cadd (mean T p x) (u.meter.read z)) := by
  have ha := mean_add T d hx 1
  simp only [dil_one_eq] at ha
  unfold endpoint
  rw [← ha,← T.law.act]
  exact congrArg T.phi (funext fun v => extend_read u.meter (p.prod z d) e (x v) b
    ((hx v).prod z.balanced (depends p _) z.dep (Finset.disjoint_coe.mpr d)))

include hx in
theorem segment_eq (b : P → G) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    cadd (dil (1-t) (mean T p x)) (dil t (endpoint T (x := x) d e b)) =
      u.meter.act (turn (p.prod z d) (e ∘ b))⁻¹ (cadd (mean T p x) (dil t (u.meter.read z))) := by
  have hf : u.meter.act (turn (p.prod z d) (e ∘ b))⁻¹ (mean T p x) = mean T p x := by
    rw [← map_inv]
    exact mean_fixed T hx d _
  rw [weighted (mean T p x) (u.meter.read z) ht ht',act_add,act_scale,act_scale,hf,
    endpoint_eq T d hx]

include hx in
theorem from_coincidence (b c : P → G) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : cadd (dil (1-t) (mean T p x)) (dil t (endpoint T (x := x) d e b)) =
      cadd (dil (1-t) (mean T p x)) (dil t (endpoint T (x := x) d e c))) :
    u.meter.act (turn (p.prod z d) (e ∘ (b * c⁻¹))) (cadd (mean T p x) (dil t (u.meter.read z))) =
      cadd (mean T p x) (dil t (u.meter.read z)) := by
  rw [segment_eq T d hx e b ht ht',segment_eq T d hx e c ht ht'] at h
  exact difference_fixed _ _ _ _ _ h

end
end Tame.Column
