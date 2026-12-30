module
public import Tame.UniformBit
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
The finite wreath product and the two quotient coordinates of Section 4.
The quotient by the twisted complement is represented by its action on f.
-/

namespace Tame
open SemidirectProduct Multiplicative

abbrev Bit := ZMod 2
abbrev Mask (H : Type*) := H → Multiplicative Bit

variable {G H : Type*} [Group G] [Group H]

def shiftMask (H : Type*) [Group H] : H →* MulAut (Mask H) where
  toFun h :=
    { toFun := fun f y => f (h⁻¹ * y)
      invFun := fun f y => f (h * y)
      left_inv := fun f => by funext y; simp
      right_inv := fun f => by funext y; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext f y; change f (1⁻¹ * y) = f y; simp
  map_mul' a b := by
    ext f y
    change f ((a*b)⁻¹ * y) = f (b⁻¹ * (a⁻¹ * y))
    rw [mul_inv_rev, mul_assoc]

abbrev Wreath (H : Type*) [Group H] := Mask H ⋊[shiftMask H] H

instance finiteSemidirect {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    {ρ : B →* MulAut A} : Finite (A ⋊[ρ] B) :=
  Finite.of_equiv (A × B) equivProd.symm

namespace Wreath

def enter (h : H) : Wreath H := inr h
def push (x : Wreath H) (f : Mask H) : Mask H := x.left * shiftMask H x.right f

@[simp] theorem push_one (f : Mask H) : push 1 f = f := by
  simp [push]

theorem push_mul (x y : Wreath H) (f : Mask H) :
    push (x*y) f = push x (push y f) := by
  simp [push, mul_assoc]

theorem eq_of_push {x y : Wreath H} {f : Mask H} (hr : x.right = y.right)
    (hp : push x f = push y f) : x = y := by
  unfold push at hp
  rw [hr] at hp
  exact SemidirectProduct.ext (mul_right_cancel hp) hr

/-- The second component is a concrete model of the coset modulo L₂. -/
def raw (f : Mask H) (x y : Wreath H) := (x.right, push y f)

theorem recover {x y z w : Wreath H} {f : Mask H}
    (hd : raw f x y = raw f z w) (hq : x * y⁻¹ = z * w⁻¹) : x = z := by
  obtain ⟨hr, hp⟩ := Prod.mk.inj hd
  apply eq_of_push (f := f) hr
  calc
    _ = push (x * y⁻¹) (push y f) := by rw [← push_mul, inv_mul_cancel_right]
    _ = push (z * w⁻¹) (push w f) := by rw [hq, hp]
    _ = _ := by rw [← push_mul, inv_mul_cancel_right]

def blink (x : Wreath H) : Bit := (x.left x.right).toAdd
def step (f : Mask H) (h : H) : Wreath H := inl (shiftMask H h f * f⁻¹)
def mate (f : Mask H) (h : H) : Wreath H := (enter h)⁻¹ * step f h

theorem push_step (f : Mask H) (h : H) : push (step f h) f = push (enter h) f := by
  simp [push, step, enter, mul_assoc]

theorem push_mate (f : Mask H) (h : H) : push (mate f h) f = f := by
  rw [mate, push_mul, push_step, ← push_mul, inv_mul_cancel, push_one]

theorem raw_invariant (f : Mask H) (h : H) (x y : Wreath H) :
    raw f (x * step f h) (y * mate f h) = raw f x y := by
  simp [raw, push_mul, push_mate, step]

theorem blink_step {f : Mask H} (hf : f 1 = 1) (h : H) (x : Wreath H) :
    blink (x * step f h) = blink x + (f h⁻¹).toAdd := by
  change ((x.left (x.right * 1)) *
    ((shiftMask H h f * f⁻¹) (x.right⁻¹ * (x.right * 1)))).toAdd = _
  rw [mul_one, inv_mul_cancel, Pi.mul_apply, Pi.inv_apply, hf, inv_one, mul_one, toAdd_mul]
  change blink x + (f (h⁻¹ * 1)).toAdd = _
  rw [mul_one]

end Wreath
end Tame
