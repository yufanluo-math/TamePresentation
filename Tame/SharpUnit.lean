module
public import Tame.SharpCopy
public import OAI.NumberTheory.ShaFiniteness.Edge.Rays

@[expose] public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv Real
namespace Tame.Column
open Tame.Switch
noncomputable section

open ProbabilityTheory
variable {P Z A G : Type} [Group G]
  {V F : Type} [Fintype V] {w : V → ℝ}
  [FlagTheory.{1}] {u : Ops.Site w F} (T : TensorModel u)
  {p : Reg P} {x : V → P → A} {z : Reg Z}
  (h : Disjoint p.bits z.bits) (hx : ∀ v, Balanced (fun i => x v (p i)))
  (e : G →* Perm Z)

def unit (Z : Type) := (Real.sqrt (log (Nat.card Z)))⁻¹

omit [FlagTheory] in
theorem unit_pos (hz : 1 < Nat.card Z) : 0 < unit Z :=
  inv_pos.mpr (Real.sqrt_pos.mpr (log_pos (by exact_mod_cast hz)))

omit [FlagTheory] in
theorem unit_norm (hz : 1 < Nat.card Z) : (unit Z)^2 * log (Nat.card Z) = 1 := by
  have a : 0 < log (Nat.card Z) := log_pos (by exact_mod_cast hz)
  rw [unit,inv_pow, Real.sq_sqrt a.le, inv_mul_cancel₀ a.ne']

include hx in
theorem normalized_diff (hz : 1 < Nat.card Z) (v : V) (b : P → G) :
    displ (dil (unit Z) (u.meter.read (fun i => x v (p i))))
      (dil (unit Z) (u.meter.read (extend (p.prod z h) e (x v) b))) = gaussianReal 0 1 := by
  let g := turn (p.prod z h) (e ∘ b)
  have ha := (hx v).prod z.balanced (depends p _) z.dep (Finset.disjoint_coe.mpr h)
  let a := u.meter.read (fun i => x v (p i))
  have fix : u.meter.act g⁻¹ a = a := by
    rw [show g = turn (p.prod z h) (e ∘ b) from rfl, ← map_inv]
    exact fixes_base u.meter (p.prod z h) (x v) _ (hx v)
  have ext : u.meter.read (extend (p.prod z h) e (x v) b) =
      u.meter.act g⁻¹ (cadd a (u.meter.read z)) := extend_read _ _ _ _ _ ha
  rw [ext,← act_scale]
  have f : u.meter.act g⁻¹ (dil (unit Z) a) = dil (unit Z) a := by rw [act_scale,fix]
  change displ (dil (unit Z) a) _ = _
  rw [← f, Meter.act, displ_gateAct, dil_cadd, Edge.displ_add_left,
    u.meter.law_dil_read z.balanced (unit_pos hz).le, u.normalized, ENNReal.ofReal_one,
    one_smul, unit_norm hz, Real.toNNReal_one]

include hx in
theorem normalized_radius (hz : 1 < Nat.card Z) (b : P → G) :
    dist (dil (unit Z) (mean T p x)) (dil (unit Z) (endpoint T (x := x) h e b)) = 1 := by
  let g := turn (p.prod z h) (e ∘ b)
  have f : u.meter.act g⁻¹ (dil (unit Z) (mean T p x)) = dil (unit Z) (mean T p x) := by
    rw [act_scale, show g = turn (p.prod z h) (e ∘ b) from rfl, ← map_inv, mean_fixed T hx h]
  have E : endpoint T (x := x) h e b =
      u.meter.act g⁻¹ (cadd (mean T p x) (u.meter.read z)) := endpoint_eq T h hx e b
  rw [E,← act_scale,← f,Meter.act,dist_gateAct,dil_cadd,dist_comm,dist_cadd_left]
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [u.meter.size_dil_read_sq z.balanced (unit_pos hz).le, unit_norm hz, u.normalized, one_mul,
    one_pow]

end
end Tame.Column
