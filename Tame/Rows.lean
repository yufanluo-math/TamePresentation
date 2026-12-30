module
public import Tame.Cocycles
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
Section 4.1. Pigeonhole on a cyclic subgroup and the local partitions.
-/
namespace Tame
open Function Set

theorem exists_large_fiber {X Y : Type*} [Finite X] [Finite Y] [Nonempty Y] (f : X → Y) :
    ∃ y : Y, Nat.card X ≤ Nat.card Y * Nat.card {x : X // f x = y} := by
  classical
  let := Fintype.ofFinite Y
  obtain ⟨y, hy⟩ := Finite.exists_max (fun z => Nat.card {x : X // f x = z})
  refine ⟨y, ?_⟩
  calc
    Nat.card X = ∑ z : Y, Nat.card {x : X // f x = z} := by
      rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f)]
    _ ≤ ∑ _z : Y, Nat.card {x : X // f x = y} :=
      Finset.sum_le_sum (fun z _ => hy z)
    _ = _ := by simp [Nat.card_eq_fintype_card]

variable {G H A I : Type*} [Group G] [Group H] [Group A]

def entryPartition (g : I → H) : Subgroup (I → H) where
  carrier := {x | ∀ i j, g i = g j → x i = x j}
  one_mem' := fun _ _ _ => rfl
  mul_mem' {x y} hx hy i j h := by
    rw [Pi.mul_apply, Pi.mul_apply, hx i j h, hy i j h]
  inv_mem' {x} hx i j h := by rw [Pi.inv_apply, Pi.inv_apply, hx i j h]

theorem entryPartition_mul_right (g : I → H) (x : H) :
    entryPartition (fun i => g i * x) = entryPartition g := by
  ext y
  change (∀ i j, g i * x = g j * x → y i = y j) ↔ _
  simp only [mul_left_inj]
  rfl

theorem ratio_fixed {g x c : I → H} {i j : I} (he : g i = g j)
    (hc : c ∈ entryPartition g) :
    (x * c) i * ((x * c) j)⁻¹ = x i * (x j)⁻¹ := by
  rw [Pi.mul_apply, Pi.mul_apply, hc i j he, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel_right]

/-- Taking a different representative of the same decomposition coset does not change
the partition of the inverse row. -/
theorem entryPartition_mul_left (φ : I → (G →* H)) {u v : G}
    (common : ∀ i j, φ i v = φ j v) :
    entryPartition (fun i => (φ i (v * u))⁻¹) =
      entryPartition (fun i => (φ i u)⁻¹) := by
  ext y
  change (∀ i j, (φ i (v * u))⁻¹ = (φ j (v * u))⁻¹ → y i = y j) ↔
    (∀ i j, (φ i u)⁻¹ = (φ j u)⁻¹ → y i = y j)
  simp only [inv_inj, map_mul]
  exact forall_congr' fun i => forall_congr' fun j => by rw [common i j, mul_right_inj]

namespace Z1

variable {ρ : G →* MulAut A}

instance : Nonempty (Z1 ρ) := ⟨⟨fun _ => 1, fun _ _ => by simp⟩⟩

/-- Row images lie in a *single* copy of the coefficient group. -/
theorem row_bound [Finite A] (φ : I → Z1 ρ) (x : G) :
    Nat.card (range fun i => (φ i).asSection x) ≤ Nat.card A := by
  apply Nat.card_le_card_of_injective (fun z => z.val.left)
  rintro ⟨_, ⟨i,rfl⟩⟩ ⟨_, ⟨j,rfl⟩⟩ h
  apply Subtype.ext
  change (φ i).val x = (φ j).val x at h
  change (⟨(φ i).val x, x⟩ : A ⋊[ρ] G) = ⟨(φ j).val x, x⟩
  rw [h]

abbrev Fiber (ρ : G →* MulAut A) (g : G) (a : A) :=
  {c : Z1 ρ // c.val g = a}

theorem large_columns [Finite G] [Finite A] (ρ : G →* MulAut A) (D : Subgroup G)
    [IsCyclic D] :
    ∃ (g : G) (a : A), Subgroup.zpowers g = D ∧
      Nat.card (Z1 ρ) ≤ Nat.card A * Nat.card (Fiber ρ g a) ∧
      (∀ x ∈ D, ∀ i j : Fiber ρ g a, i.val.asSection x = j.val.asSection x) ∧
      Injective (fun i : Fiber ρ g a => i.val.asSection) ∧
      ∀ x : G, Nat.card (range fun i : Fiber ρ g a => i.val.asSection x) ≤ Nat.card A := by
  obtain ⟨g, hg⟩ := D.isCyclic_iff_exists_zpowers_eq.mp ‹IsCyclic D›
  obtain ⟨a, ha⟩ := exists_large_fiber (fun c : Z1 ρ => c.val g)
  refine ⟨g, a, hg, ha, ?_, fun i j h => Subtype.ext (asSection_injective (ρ := ρ) h),
    row_bound (ρ := ρ) (fun i : Fiber ρ g a => i.val)⟩
  intro x hx i j
  rw [← hg, Subgroup.mem_zpowers_iff] at hx
  obtain ⟨m, rfl⟩ := hx
  have he : i.val.asSection g = j.val.asSection g := by
    change (⟨i.val.val g,g⟩ : A ⋊[ρ] G) = ⟨j.val.val g,g⟩
    rw [i.property, j.property]
  exact (map_zpow i.val.asSection g m).trans
    ((congrArg (fun z => z ^ m) he).trans (map_zpow j.val.asSection g m).symm)

end Z1
end Tame
