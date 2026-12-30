module
public import Tame.Inflation
public import Tame.EmbeddingPrime

@[expose] public section

/-! The finite tables to which the two comparisons are applied. -/

open NumberField Real OAI.NumberTheory.RankCircuits
open scoped NumberField Pointwise

namespace Tame

structure Table where
  L : Type
  [field : Field L]
  [nf : NumberField L]
  [gal : IsGalois ℚ L]
  sqrtI : ∃ i : L, i ^ 2 = -1
  p : Nat.Primes
  odd : 2 < p.val
  unramified : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p.val : ℤ)})
  ι : FinEmb L p
  H : Type
  [grp : Group H]
  [finH : Finite H]
  I : Type
  [finI : Finite I]
  m : ℕ
  hm : 1 < m
  hn : m < Nat.card I
  φ : I → Gal(L/ℚ) →* H
  distinct : Function.Injective φ
  common : ∀ u v : Gal(L/ℚ), (∀ x, ‖ι (u x)‖ = ‖ι (v x)‖) →
    ∀ i j, φ i (u * v⁻¹) = φ j (u * v⁻¹)
  width : ∀ u, Nat.card (Set.range fun i => φ i u) ≤ m

attribute [instance] Table.field Table.nf Table.gal Table.grp Table.finH Table.finI

namespace Table
variable (t : Table)
abbrev J := Gal(t.L/ℚ)
noncomputable def θ : ℝ := log t.m / log (Nat.card t.I)
noncomputable def height : ℝ := heightP t.L t.p.val

theorem two_le : 2 ≤ Nat.card t.I := (t.hm.trans t.hn)

instance nontrivial : Nontrivial t.I := by
  let := Fintype.ofFinite t.I
  rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
  exact t.two_le

theorem height_ge_one : 1 ≤ t.height := heightP_one_le t.L t.p.property.pos

theorem theta_mem : t.θ ∈ Set.Ioo (0 : ℝ) 1 := by
  have ha : 1 < (t.m : ℝ) := by exact_mod_cast t.hm
  have hn : (t.m : ℝ) < Nat.card t.I := by exact_mod_cast t.hn
  have h := log_pos (ha.trans hn)
  exact ⟨div_pos (log_pos ha) h, (div_lt_one h).mpr (log_lt_log (by positivity) hn)⟩

theorem row_well_defined (u v : t.J) (h : ∀ x, ‖t.ι (u x)‖ = ‖t.ι (v x)‖) :
    entryPartition (fun i => (t.φ i u)⁻¹) = entryPartition (fun i => (t.φ i v)⁻¹) := by
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using
    entryPartition_mul_left t.φ (u := v) (t.common u v h)

end Table

def TableBound (c : ℝ) : Prop :=
  ∀ t : Table, 2/1000 ≤ c * t.height * t.θ

theorem auxiliary_of_tables {c : ℝ} (h : TableBound c) :
    AuxiliaryEstimate.{0,0} (max 2 (1 + 500 * c)) := by
  intro L _ _ _ hi p hp ho hu A _ _ ρ
  let q : Nat.Primes := ⟨p, hp⟩
  let ι : FinEmb L q := Classical.arbitrary _
  let D := MulAction.stabilizer Gal(L/ℚ) (placePrime ι)
  have : IsCyclic D := cyclic_placePrime ι hu
  obtain ⟨g, a, _, hz, he, hd, hw⟩ := Z1.large_columns ρ D
  apply Comparison.cocycle_log Nat.card_pos Nat.card_pos hz (heightP_one_le L hp.pos)
  intro hn
  have hm : 1 < Nat.card A := by
    by_contra! ha
    have heq : Nat.card A = 1 := le_antisymm ha Nat.card_pos
    have h₁ := Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun f : Z1 ρ =>
      f.val g = a))
    have h₂ := Z1.card_le_pow_rank ρ
    rw [heq, one_pow] at h₂
    exact hn.not_ge (h₁.trans (h₂.trans_eq heq.symm))
  let t : Table := {
    L := L, sqrtI := hi, p := q, odd := ho, unramified := hu, ι := ι,
    H := A ⋊[ρ] Gal(L/ℚ), finH := Finite.of_equiv (A × Gal(L/ℚ))
      SemidirectProduct.equivProd.symm, I := Z1.Fiber ρ g a, m := Nat.card A, hm := hm, hn := hn,
    φ := fun i => i.val.asSection, distinct := hd, common := fun u v e =>
      he _ (place_coset ι u v e), width := hw }
  apply Comparison.column_log (hm.trans hn)
  simpa only [Table.height, Table.θ, t, q] using h t

end Tame
