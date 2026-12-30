module
public import Tame.Translation

@[expose] public section

/-! Complementary coordinates of two disjoint registers and cancellation
after a change of the last coordinate. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv
namespace Tame
namespace Polar
noncomputable section
variable {P Y Z : Type*} {X : Type*} [Flags X] (m : Meter X)

theorem neg_sum {a b : Finset ℕ} (h : Disjoint a b) :
    neg m (a ∪ b) = cadd (neg m a) (neg m b) := by
  unfold neg
  rw [ones_union h,neg_add,m.dial_add]

theorem turn_neg {p : Reg P} {y : Reg Y} (h : Disjoint p.bits y.bits) (f : P → Perm Y) :
    m.act (Switch.turn (p.prod y h) f) (neg m y.bits) = neg m y.bits := by
  let g := Switch.turn (p.prod y h) f
  have hg : g.On (↑p.bits ∪ ↑y.bits) := by
    rw [← Finset.coe_union]
    exact (p.prod y h).gate_on (Switch.fiber f)
  have hp (i : TapeBits) : p (g i) = p i :=
    congrArg Prod.fst (Switch.turn_apply (p.prod y h) f i)
  have hout (i : TapeBits) (j : ℕ) (hj : j ∉ y.bits) : g i j = i j := by
    by_cases ha : j ∈ p.bits
    · exact (p.eq_iff.mp (hp i)) j ha
    · exact hg.out _ (fun e => e.elim ha hj)
  apply m.neg
  intro i k
  constructor
  · intro he j hj
    change g i j = g k j
    rw [hout i j hj,hout k j hj]
    exact he j hj
  · intro he j hj
    exact (hout i j hj).symm.trans ((he j hj).trans (hout k j hj))

variable {V F : Type} [Fintype V] {w : V → ℝ} [FlagTheory.{1}]
  {u : Ops.Site w F} (T : TensorModel u)

include T in
theorem subtract_append {p : Reg P} {y : Reg Y} (h : Disjoint p.bits y.bits)
    {a : P → Z} (ha : Balanced (fun i => a (p i))) :
    subtract u.meter (p.prod y h) (u.meter.read (fun i => (a (p i),y i))) =
      subtract u.meter p (u.meter.read (fun i => a (p i))) := by
  have d := Finset.disjoint_coe.mpr h
  have hx := T.ch_on (u.meter.ch_read ha (Switch.depends p _))
  have hy := T.ch_on (u.meter.ch_read y.balanced y.dep)
  have hp' := T.ch_on (neg_ch u.meter p.bits)
  have hy' := T.ch_on (neg_ch u.meter y.bits)
  rw [subtract,Reg.prod_bits,neg_sum _ h,
    u.meter.read_prod (r := fun i => a (p i)) (s := y)
      (ha.prod y.balanced (Switch.depends p _) y.dep d),
    T.block.interchange d hx hy hp' hy',read_neg,cadd_zero]
  rfl

end
end Polar
end Tame
