module
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! The bit in Section 4.4. Uniformity follows by an explicit
equivalence of every nonempty fiber with the equalizer. -/

namespace Tame
open Function Set

theorem preimage_ncard {X Y : Type*} [Finite X] (f : X → Y) (T : Set Y)
    (ht : T ⊆ range f) (k : ℕ)
    (hf : ∀ x, Nat.card {y : X // f y = f x} = k) :
    (f ⁻¹' T).ncard = T.ncard * k := by
  classical
  have hfin : Finite T := ((finite_range f).subset ht).to_subtype
  let := Fintype.ofFinite T
  let e : (Σ t : T, {x : X // f x = t.val}) ≃ ↥(f ⁻¹' T) :=
    { toFun := fun z => ⟨z.2.val, show f z.2.val ∈ T from z.2.property.symm ▸ z.1.property⟩
      invFun := fun x => ⟨⟨f x.val, x.property⟩, x.val, rfl⟩
      left_inv := by
        rintro ⟨⟨y, hy⟩, x, hx⟩
        change f x = y at hx
        subst y
        rfl
      right_inv := by intro x; rfl }
  have hc (t : T) : Nat.card {x : X // f x = t.val} = k := by
    obtain ⟨x, hx⟩ := ht t.property
    rw [← hx]
    exact hf x
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_sigma]
  simp_rw [hc]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

variable {G H : Type*} [Group G] [Group H] (φ ψ : G →* H)

/-- Inverse of the letter h in the paper. -/
def diff (x : G) := (ψ x)⁻¹ * φ x

theorem diff_eq_iff (x u : G) :
    diff φ ψ x = diff φ ψ u ↔ x * u⁻¹ ∈ φ.eqLocus ψ := by
  change (ψ x)⁻¹ * φ x = (ψ u)⁻¹ * φ u ↔ φ (x * u⁻¹) = ψ (x * u⁻¹)
  rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_iff_eq_mul,
    mul_inv_eq_iff_eq_mul, mul_assoc]

def fiberEquiv (u : G) :
    {x // diff φ ψ x = diff φ ψ u} ≃ ↥(φ.eqLocus ψ) :=
  Equiv.subtypeEquiv (Equiv.mulRight u⁻¹) fun x => diff_eq_iff φ ψ x u

theorem diff_uniform [Finite G] (T : Set H) (ht : T ⊆ range (diff φ ψ)) :
    (diff φ ψ ⁻¹' T).ncard = T.ncard * Nat.card (φ.eqLocus ψ) :=
  preimage_ncard _ _ ht _ (fun u => Nat.card_congr (fiberEquiv φ ψ u))

theorem balanced_cut [Finite G] (hne : φ ≠ ψ) :
    ∃ T ⊆ range (diff φ ψ), 1 ∉ T ∧
      Nat.card G ≤ 3 * (diff φ ψ ⁻¹' T).ncard ∧
      Nat.card G ≤ 3 * (diff φ ψ ⁻¹' Tᶜ).ncard := by
  let R := range (diff φ ψ)
  have hf : R.Finite := finite_range _
  have : Finite R := hf.to_subtype
  have h1 : (1 : H) ∈ R := ⟨1, by simp [diff]⟩
  have hr : 1 < R.ncard := by
    rw [Set.one_lt_ncard_iff_nontrivial]
    obtain ⟨x, hx⟩ := DFunLike.exists_ne hne
    refine ⟨diff φ ψ x, ⟨x, rfl⟩, 1, h1, ?_⟩
    rw [diff, Ne, inv_mul_eq_one]
    exact Ne.symm hx
  have hd : R.ncard / 2 ≤ (R \ {1}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem h1]
    omega
  obtain ⟨T, htr, ht⟩ := Set.exists_subset_card_eq hd
  have sub : T ⊆ R := htr.trans sdiff_subset
  have hR : Nat.card G = R.ncard * Nat.card (φ.eqLocus ψ) := by
    have he : diff φ ψ ⁻¹' R = univ := eq_univ_iff_forall.mpr fun x => ⟨x,rfl⟩
    simpa only [he, ncard_univ] using diff_uniform φ ψ R le_rfl
  refine ⟨T, sub, fun h => (htr h).2 rfl, ?_, ?_⟩
  · rw [diff_uniform _ _ _ sub, hR, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · have he : diff φ ψ ⁻¹' Tᶜ = diff φ ψ ⁻¹' (R \ T) := by
      ext x
      exact ⟨fun h => ⟨⟨x,rfl⟩, h⟩, fun h => h.2⟩
    rw [he, diff_uniform _ _ _ sdiff_subset, Set.ncard_sdiff sub (hf.subset sub), hR, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

end Tame
