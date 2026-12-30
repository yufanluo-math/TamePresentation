module
public import Tame.Position
public import Tame.DyadicSize

@[expose] public section

/-! The padded reading is an independent coordinate. The corrected
permutation has exactly the prescribed effect even on exceptional points. -/

namespace Tame.Table
open Tame.Dyadic
open scoped Classical
noncomputable section

variable {t : Table} {d : Shape} {k : ℕ}
  (i j : t.I) (f : Mask t.H) (code : t.Raw ↪ Pad k)

def padRead (x : t.X d k) := x.2.1 + code (descriptor i j f x.1)

def padCoord : t.X d k ≃ Pad k × Space t.Γ d × Bit where
  toFun x := (padRead i j f code x, x.1, x.2.2)
  invFun y := (y.2.1, y.1 - code (descriptor i j f y.2.1), y.2.2)
  left_inv x := by simp [padRead]
  right_inv x := by simp [padRead]

def visibleBit (i : t.I) (x : t.X d k) : Bit := digit i x.1 + x.2.2

theorem bit_recovery {x y : t.X d k}
    (hd : padRead i j f code x = padRead i j f code y)
    (hr : ratioX i j x = ratioX i j y) (hw : x.2 = y.2) :
    visibleBit i x = visibleBit i y := by
  rw [padRead, padRead, hw] at hd
  rw [visibleBit, visibleBit, hw]
  exact congrArg (· + y.2.2) (digit_recover (code.injective (add_left_cancel hd)) hr)

def supplement (b : Bit) (p : Space t.Γ d) := if regular p then (0 : Bit) else b

def toggle (b : Bit) : Equiv.Perm (t.X d k) where
  toFun x := (x.1, x.2.1, x.2.2 + supplement (t := t) b x.1)
  invFun x := (x.1, x.2.1, x.2.2 - supplement (t := t) b x.1)
  left_inv x := by simp
  right_inv x := by simp

def corrected (u : t.J) : Equiv.Perm (t.X d k) :=
  (act (t.gate i j f u) 0).trans (toggle (t.bit i j f u))

theorem corrected_regular (u : t.J) (x : t.X d k) (h : regular x.1) :
    corrected i j f u x = act (t.gate i j f u) 0 x := by
  have hh : regular (act (t.gate i j f u) 0 x).1 := (regular_translate _ _ _).mpr h
  simp [corrected, toggle, supplement, hh]

theorem corrected_pad (u : t.J) (x : t.X d k) :
    padRead i j f code (corrected i j f u x) = padRead i j f code x := by
  exact congrArg (fun z => x.2.1 + code z) (descriptor_act i j f u x.1)

theorem corrected_bit (hf : f 1 = 1) (u : t.J) (x : t.X d k) :
    visibleBit i (corrected i j f u x) = visibleBit i x + t.bit i j f u := by
  by_cases h : regular x.1
  · rw [corrected_regular _ _ _ _ _ h]
    change digit i (translate (t.gate i j f u) 0 x.1) + x.2.2 = digit i x.1 + x.2.2 + _
    rw [digit_act _ _ hf u _ h, add_right_comm]
  · change digit i (translate (t.gate i j f u) 0 x.1) +
      (x.2.2 + supplement (t := t) (t.bit i j f u) (translate (t.gate i j f u) 0 x.1)) = _
    rw [fixed_translate _ _ _ h, supplement, ite_eq_right h, visibleBit, add_assoc]

theorem correction_support (u : t.J) :
    {x : t.X d k | corrected i j f u x ≠ act (t.gate i j f u) 0 x} ⊆
      {x | ¬regular x.1} := fun x hx h => hx (corrected_regular i j f u x h)

theorem corrected_twice (u v : t.J) (x : t.X d k) :
    corrected i j f v (corrected i j f u x) =
      act (t.gate i j f u * t.gate i j f v) 0
        (toggle (t.bit i j f u + t.bit i j f v) x) := by
  apply Prod.ext
  · change translate _ 0 (translate _ 0 x.1) = translate _ 0 x.1
    rw [translate_twice, zero_add]
  · apply Prod.ext
    · rfl
    · change (x.2.2 + supplement (t := t) _ (translate _ 0 x.1)) +
        supplement (t := t) _ (translate _ 0 (translate _ 0 x.1)) =
        x.2.2 + supplement (t := t) _ x.1
      by_cases hr : regular x.1 <;> simp [supplement, regular_translate, hr, add_assoc]

end
end Tame.Table
