module
public import Tame.TemplateMotion
public import Tame.StateOrthogonal

@[expose] public section

/-! The two instances of the common template and the small correction
to the local transformation, all on the unscaled negative position. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Table.Packet
open Tame.Polar Tame.Switch Tame.Array Tame.Dyadic
noncomputable section

variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {V F : Type} [Fintype V] {w : V → ℝ} [FlagTheory.{1}]
  {u : Ops.Site w F} (T : TensorModel u)
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  (i j : t.I) (f : Mask t.H) (a : Fin N) (v σ : t.J)

include T hp in
theorem minus_as_subtract :
    neg u.meter y.bits = subtract u.meter (p.prod y hp) (u.meter.read p) := by
  have hx := T.ch_on (u.meter.ch_read p.balanced p.dep)
  have hz := T.ch_on (neg_ch u.meter p.bits)
  have hy := T.ch_on (neg_ch u.meter y.bits)
  rw [subtract,Reg.prod_bits,neg_sum _ hp,
    ← (T.block.rotates (Finset.disjoint_coe.mpr hp) hx hz hy).assoc,read_neg,zero_cadd]

include T in
theorem image_neg (e : Equiv.Perm (s.U N l)) :
    u.meter.act (recode (p.prod y hp) e) (neg u.meter y.bits) =
      subtract u.meter (p.prod y hp) (u.meter.read (fun k => (e (p.prod y hp k)).1)) := by
  let r := p.prod y hp
  have hn : u.meter.act (recode r e) (neg u.meter r.bits) = neg u.meter r.bits :=
    act_neg _ (r.gate_on _).inv
  rw [minus_as_subtract T hp,subtract,act_add,hn]
  exact congrArg (fun z => cadd z (neg u.meter r.bits))
    (recode_read u.meter r e Prod.fst r.balanced.fst)

include T in
theorem reindex_neg :
    u.meter.act (reindex hp i j f v σ) (neg u.meter y.bits) = neg u.meter y.bits := by
  rw [reindex,image_neg T hp,minus_as_subtract T hp]
  exact congrArg (subtract u.meter (p.prod y hp))
    (u.meter.read_equiv p.balanced (renameBody (Z := s.Out) (A := Fin N) (Y := Positions l)
      (relabel (localRow v σ) (delta i j f v σ) 1 1)))

include T in
theorem first_image :
    u.meter.act (coding hp i j f a v σ) (neg u.meter y.bits) =
    u.meter.act (raw hp i j f a v) (neg u.meter y.bits) := by
  rw [coding,Meter.act,gateAct_mul]
  exact congrArg (u.meter.act (raw hp i j f a v)) (reindex_neg T hp i j f v σ)

include T in
theorem second_image :
    u.meter.act (coding hp i j f a v σ) (u.meter.act (tick hp a) (neg u.meter y.bits)) =
    u.meter.act (global hp a σ) (neg u.meter y.bits) := by
  unfold Meter.act
  rw [← gateAct_mul,coding_tick,gateAct_mul]
  exact congrArg (u.meter.act (global hp a σ)) (reindex_neg T hp i j f v σ)

include T in
theorem correction_dist :
    dist (u.meter.act (raw hp i j f a v) (neg u.meter y.bits))
      (u.meter.act (move hp i j f a v) (neg u.meter y.bits)) ≤
      2 * √(log 2 + ξ * entropy l) := by
  have h := s.correct_bound T.tensor a i j f v (p.prod y hp)
  rw [u.normalized,one_mul] at h
  rw [raw,image_neg T hp,show move hp i j f a v = recode (p.prod y hp) (change i j f a v)
    from rfl,image_neg T hp,subtract,subtract]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self,add_zero]
  exact h

end
end Tame.Table.Packet
