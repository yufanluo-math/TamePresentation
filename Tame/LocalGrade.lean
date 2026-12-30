module
public import Tame.TemplateMotion
public import Tame.LocalPair

@[expose] public section

/-! Comparison on a single fixed branch template. Applying the reference
clock changes the side flag but leaves both visible flags fixed. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Table.Packet
open Tame.Polar Tame.Switch Tame.Array Tame.Dyadic
noncomputable section

variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {V F : Type} [Fintype V] {w : V → ℝ}
  {u : Ops.Site w F} (T : TensorModel u)
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits) (a : Fin N)

theorem tick_visible :
    u.meter.act (tick hp a) (visible u (p.prod y hp) 1) = visible u (p.prod y hp) 1 := by
  let r := p.prod y hp
  have hn : u.meter.act (tick hp a) (neg u.meter r.bits) = neg u.meter r.bits :=
    act_neg _ (r.gate_on _).inv
  rw [visible,subtract,act_add,hn]
  have he := s.preserves (entryPartition (1 : t.Γ)).one_mem 1
  exact congrArg (fun z => cadd z (neg u.meter r.bits))
    (base_invariant u.meter r (fun z => s.old 1 z.1) _
      (old_balanced 1 r.balanced.fst) (Array.gate_before _ _ _ he))

theorem tick_Q : u.meter.act (tick hp a) (Q u (p.prod y hp) 1) = Q u (p.prod y hp) 1 :=
  Q_fixed u.meter (r := p.prod y hp) _ _ (Array.gate_after _ _ _)

theorem tick_pair : pair (visible u (p.prod y hp) 1) (u.meter.act (tick hp a) (side u p 1)) =
    pair (visible u (p.prod y hp) 1) (side u p 1) := by
  conv_lhs => rw [← tick_visible (u := u) hp a]
  exact pair_gateAct ..

theorem tick_side :
    cadd (Q u (p.prod y hp) 1) (u.meter.act (tick hp a) (side u p 1)) = 0 := by
  rw [← tick_Q (u := u) hp a,← act_add]
  have he : cadd (Q u (p.prod y hp) 1) (side u p 1) = 0 :=
    fresh_side 1 (p.prod y hp)
  rw [he]
  exact gateAct_zero ..

include T in
theorem tick_minus :
    cadd (visible u (p.prod y hp) 1) (u.meter.act (tick hp a) (side u p 1)) =
      u.meter.act (tick hp a) (neg u.meter y.bits) := by
  rw [← tick_visible (u := u) hp a,← act_add,visible_side T hp]

include T in
theorem graded [NeZero N] (hl : 0 < l) (g : Mesh) :
    let x := Q u (p.prod y hp) 1
    let z := neg u.meter y.bits
    dist (pushF (g.grade x).slice z)
      (pushF (g.grade x).slice (u.meter.act (tick hp a) z)) ≤
      2*√(2*s.beta N l) + 2*g.w + 2*dist x (g.trim x) := by
  have he := local_beta T hp 1 hl
  have ef : cadd (Q u (p.prod y hp) 1) (side u p 1) = 0 :=
    fresh_side 1 (p.prod y hp)
  have h := g.compare _ u.normalized (visible u (p.prod y hp) 1) _ _
    ef (tick_side hp a) he (by rw [tick_pair];exact he)
  rw [visible_side T hp,tick_minus T hp] at h
  exact h

end
end Tame.Table.Packet
