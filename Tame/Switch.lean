module
public import Tame.Control
public import Tame.Direction
public import OAI.NumberTheory.ShaFiniteness.Flags.Reading

@[expose] public section

/-! Stabilizers of flags under permutations controlled by a first register. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv
namespace Tame
namespace Switch
noncomputable section
variable {P Z D : Type*} {X : Type*} [Flags X] (m : Meter X)

def fiber : (P → Perm Z) →* Perm (P × Z) where
  toFun f := prodCongrRight f
  map_mul' _ _ := Equiv.ext fun _ => rfl
  map_one' := Equiv.ext fun _ => rfl

def turn (q : Reg (P × Z)) : (P → Perm Z) →* Gate := q.gate.comp fiber

@[simp] theorem turn_apply (q : Reg (P × Z)) (f : P → Perm Z) (i : TapeBits) :
    q (turn q f i) = ((q i).1, f (q i).1 (q i).2) := by
  change q (q.gate (fiber f) i) = _
  rw [Reg.gate_apply]
  rfl

def fixes (q : Reg (P × Z)) (B : X) : Subgroup (P → Perm Z) where
  carrier := {f | m.act (turn q f) B = B}
  one_mem' := by simp [Meter.act]
  mul_mem' := by
    intro f g hf hg
    change m.act (turn q (f * g)) B = B
    rw [map_mul, Meter.act, gateAct_mul]
    change m.act (turn q f) (m.act (turn q g) B) = B
    rw [show m.act (turn q g) B = B from hg]
    exact hf
  inv_mem' := by
    intro f hf
    change m.act (turn q f⁻¹) B = B
    rw [map_inv]
    exact (congrArg (m.act (turn q f)⁻¹)
      (show m.act (turn q f) B = B from hf)).symm.trans (inv_gateAct_cancel ..)

theorem act_add (g : Gate) (x y : X) : m.act g (cadd x y) = cadd (m.act g x) (m.act g y) :=
  gateAct_cadd ..
theorem act_scale (g : Gate) (t : ℝ) (x : X) : m.act g (dil t x) = dil t (m.act g x) :=
  gateAct_dil ..

theorem weighted (x y : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    cadd x (dil t y) = cadd (dil (1-t) x) (dil t (cadd x y)) := by
  rw [dil_cadd, ← (rotates_dil x (dil t y) _ _).assoc,
    ← dil_add (sub_nonneg.mpr ht') ht,sub_add_cancel,dil_one_eq]

theorem fixes_segment {g : Gate} {x y : X} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : m.act g x = x) (hy : m.act g (cadd x y) = cadd x y) :
    m.act g (cadd x (dil t y)) = cadd x (dil t y) := by
  rw [weighted x y ht ht', act_add,act_scale,act_scale,hx,hy]

variable (q : Reg (P × Z)) (a : P → D)

theorem fixes_base (f : P → Perm Z) (ha : Balanced (fun i => a (q i).1)) :
    m.act (turn q f) (m.read (fun i => a (q i).1)) = m.read (fun i => a (q i).1) := by
  apply m.act_read _ ha ha
  intro i j
  simp only [turn_apply]

theorem fixes_segment_read (f : P → Perm Z)
    (hc : ∀ i j, a i = a j → f i = f j)
    (h : Balanced (fun i => (a (q i).1,(q i).2)))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    m.act (turn q f) (cadd (m.read (fun i => a (q i).1)) (dil t (m.read (fun i => (q i).2)))) =
      cadd (m.read (fun i => a (q i).1)) (dil t (m.read (fun i => (q i).2))) := by
  apply fixes_segment m ht ht' (fixes_base m q a f h.fst)
  rw [← m.read_prod (r := fun i => a (q i).1) (s := fun i => (q i).2) h]
  apply m.act_read _ h h
  intro i j
  simp only [turn_apply,Prod.mk.injEq]
  exact and_congr_right fun hij => by rw [hc _ _ hij, (f _).injective.eq_iff]

end
end Switch
end Tame
