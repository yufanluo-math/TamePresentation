module
public import Tame.Cocycles
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group

@[expose] public section

/-! Coordinate cocycles on a crown-based power. -/

namespace Tame
open Function
variable {B : Type*} [Group B] (A : Subgroup B) [A.Normal] (r : ℕ)

def crown : Subgroup (Fin r → B) where
  carrier := { x | ∀ i j, QuotientGroup.mk' A (x i) = QuotientGroup.mk' A (x j) }
  one_mem' _ _ := rfl
  mul_mem' {x y} hx hy i j := by
    change QuotientGroup.mk' A (x i * y i) = QuotientGroup.mk' A (x j * y j)
    rw [map_mul, map_mul, hx i j, hy i j]
  inv_mem' {x} hx i j := by
    change QuotientGroup.mk' A (x i)⁻¹ = QuotientGroup.mk' A (x j)⁻¹
    rw [map_inv, map_inv, hx i j]

namespace crown

variable {A r}

def coord (i : Fin r) : crown A r →* B where
  toFun x := x.val i
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The base group A^r sits in the fibre product. -/
def base (a : Fin r → A) : crown A r :=
  ⟨fun i => a i, fun i j =>
    ((QuotientGroup.eq_one_iff _).mpr (a i).property).trans
      ((QuotientGroup.eq_one_iff _).mpr (a j).property).symm⟩

def Compatible (s : crown A r →* B) : Prop :=
  ∀ (x : crown A r) (i : Fin r), QuotientGroup.mk' A (coord i x) = QuotientGroup.mk' A (s x)

def action (s : crown A r →* B) : crown A r →* MulAut A :=
  MulAut.conjNormal.comp s

def column {s : crown A r →* B} (h : Compatible s) (i : Fin r) : Z1 (action s) := by
  let c : crown A r → A := fun x => ⟨coord i x * (s x)⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' A (coord i x * (s x)⁻¹) = 1
    rw [map_mul, map_inv, h x i, mul_inv_cancel]⟩
  refine ⟨c, fun x y => Subtype.ext ?_⟩
  change coord i (x*y) * (s (x*y))⁻¹ = (coord i x * (s x)⁻¹) *
    (s x * (coord i y * (s y)⁻¹) * (s x)⁻¹)
  rw [map_mul, map_mul]
  group

theorem coord_compatible (j : Fin r) : Compatible (coord (A := A) j) :=
  fun x i => x.property i j

theorem column_injective [Nontrivial A] {s : crown A r →* B} (h : Compatible s) :
    Injective (column h) := by
  intro i j e
  by_contra hij
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  let x : Fin r → A := fun k => if k = i then a else 1
  have he := congrArg (fun c : Z1 (action s) => (c.val (base x) : B)) e
  change (x i : B) * (s (base x))⁻¹ = (x j : B) * (s (base x))⁻¹ at he
  have hx : x i = x j := Subtype.ext (mul_right_cancel he)
  exact ha (by simpa [x, Ne.symm hij] using hx)

theorem many_columns [Finite B] [Nontrivial A] (j : Fin r) :
    r ≤ Nat.card (Z1 (action (coord (A := A) j))) := by
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _
    (column_injective (coord_compatible (A := A) j))

end crown
end Tame
