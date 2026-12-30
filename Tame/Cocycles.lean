module
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Nonabelian cocycles and the column representation

Section 1 and Section 4.1 of the manuscript.  We count actual cocycles, without
identifying cohomologous ones.  No commutativity hypothesis is made on A.
-/

namespace Tame
open Function

variable {G H A : Type*} [Group G] [Group H] [Group A]

/-- The inhomogeneous 1-cocycle condition with values in a possibly nonabelian group. -/
def IsCocycle (ρ : G →* MulAut A) (c : G → A) : Prop :=
  ∀ x y : G, c (x * y) = c x * ρ x (c y)

abbrev Z1 (ρ : G →* MulAut A) := { c : G → A // IsCocycle ρ c }

namespace Z1
variable {ρ : G →* MulAut A}

@[simp] theorem eval_one (c : Z1 ρ) : c.val 1 = 1 := by
  have h := c.property 1 1
  rw [one_mul, map_one, MulAut.one_apply] at h
  exact mul_left_cancel (show c.val 1 * c.val 1 = c.val 1 * 1 by rw [← h, mul_one])

theorem eval_inv (c : Z1 ρ) (x : G) : c.val x⁻¹ = ρ x⁻¹ (c.val x)⁻¹ := by
  have h := c.property x⁻¹ x
  rw [inv_mul_cancel, eval_one] at h
  rw [map_inv (ρ x⁻¹)]
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The agreement set is a subgroup even for nonabelian coefficients. -/
def agree (c d : Z1 ρ) : Subgroup G where
  carrier := { x | c.val x = d.val x }
  one_mem' := by change c.val 1 = d.val 1; simp
  mul_mem' := by
    intro x y hx hy
    change c.val x = d.val x at hx
    change c.val y = d.val y at hy
    change c.val (x * y) = d.val (x * y)
    rw [c.property x y, d.property x y, hx, hy]
  inv_mem' := by
    intro x hx
    change c.val x = d.val x at hx
    change c.val x⁻¹ = d.val x⁻¹
    rw [eval_inv, eval_inv, hx]

theorem eq_of_agree_on {s : Set G} (hs : Subgroup.closure s = ⊤)
    (c d : Z1 ρ) (h : ∀ x ∈ s, c.val x = d.val x) : c = d := by
  have ht : Subgroup.closure s ≤ agree c d := by
    rw [Subgroup.closure_le]
    exact fun x hx => h x hx
  rw [hs] at ht
  exact Subtype.ext (funext fun x => ht (show x ∈ (⊤ : Subgroup G) from trivial))

/-- Restricting to a set of generators distinguishes the columns. -/
def restriction {s : Set G} (hs : Subgroup.closure s = ⊤) : Z1 ρ ↪ (s → A) where
  toFun c x := c.val x
  inj' c d h := eq_of_agree_on hs c d (fun x hx => congrFun h ⟨x, hx⟩)

theorem card_le_pow_rank [Finite G] [Finite A] (ρ : G →* MulAut A) :
    Nat.card (Z1 ρ) ≤ Nat.card A ^ Group.rank G := by
  obtain ⟨s, hs, hc⟩ := Group.rank_spec G
  calc
    _ ≤ Nat.card (↥s → A) := Nat.card_le_card_of_injective _
      (restriction (ρ := ρ) hc).injective
    _ = _ := by rw [Nat.card_fun, Nat.card_eq_finsetCard, hs]

/-- Register a section in the full (not necessarily split abelian) semidirect product. -/
def asSection (c : Z1 ρ) : G →* A ⋊[ρ] G where
  toFun x := ⟨c.val x, x⟩
  map_one' := by rw [eval_one]; rfl
  map_mul' x y := by rw [c.property x y]; rfl

theorem asSection_injective : Injective (asSection (ρ := ρ)) := by
  intro c d h
  apply Subtype.ext
  funext x
  exact congrArg SemidirectProduct.left (DFunLike.congr_fun h x)

/-- Inflation along any homomorphism. -/
def inflate (f : H →* G) (c : Z1 ρ) : Z1 (ρ.comp f) :=
  ⟨fun x => c.val (f x), fun x y => by
    change c.val (f (x * y)) = c.val (f x) * ρ (f x) (c.val (f y))
    rw [map_mul, c.property]⟩

theorem inflate_injective {f : H →* G} (hf : Surjective f) :
    Injective (inflate (ρ := ρ) f) := by
  intro c d he
  apply Subtype.ext
  funext x
  obtain ⟨y, rfl⟩ := hf x
  exact congrArg (fun e : Z1 (ρ.comp f) => e.val y) he

theorem card_le_inflate [Finite H] [Finite A] (ρ : G →* MulAut A)
    (f : H →* G) (hf : Surjective f) :
    Nat.card (Z1 ρ) ≤ Nat.card (Z1 (ρ.comp f)) :=
  Nat.card_le_card_of_injective _ (inflate_injective hf)

end Z1

end Tame
