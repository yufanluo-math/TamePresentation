module
public import Tame.BoundedTower
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! The version in which specified real places must split completely.
The definition quantifies over all extensions of each real embedding. -/
open scoped ComplexConjugate
noncomputable section
namespace Tame

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def RealSplit (R : Set (K →+* ℝ)) (F : IntermediateField K L) : Prop :=
  ∀ v ∈ R, ∀ σ : F →+* ℂ, (∀ x : K, σ (algebraMap K F x) = v x) →
    ∀ x, conj (σ x) = σ x

def realPart (σ : L →+* ℂ) (v : K →+* ℝ)
    (h : ∀ x : K, σ (algebraMap K L x) = v x) : IntermediateField K L where
  carrier := {x | conj (σ x) = σ x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    change conj (σ x) = σ x at hx
    change conj (σ y) = σ y at hy
    change conj (σ (x+y)) = σ (x+y)
    rw [map_add,map_add,hx,hy]
  mul_mem' {x y} hx hy := by
    change conj (σ x) = σ x at hx
    change conj (σ y) = σ y at hy
    change conj (σ (x*y)) = σ (x*y)
    rw [map_mul,map_mul,hx,hy]
  inv_mem' x hx := by
    change conj (σ x) = σ x at hx
    change conj (σ x⁻¹) = σ x⁻¹
    rw [map_inv₀,map_inv₀,hx]
  algebraMap_mem' x := by
    change conj (σ (algebraMap K L x)) = σ (algebraMap K L x)
    rw [h,Complex.conj_ofReal]

variable [Algebra.IsAlgebraic K L] {R : Set (K →+* ℝ)}

theorem RealSplit.iSup {ι : Type*} {F : ι → IntermediateField K L}
    (h : ∀ i, RealSplit R (F i)) : RealSplit R (⨆ i, F i) := by
  let E := ⨆ i, F i
  intro v hv σ hσ
  let _ : Algebra E ℂ := σ.toAlgebra
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := K) E
  let τ : L →ₐ[E] ℂ := IsAlgClosed.lift
  have he (x : E) : τ x = σ x := τ.commutes x
  have ht (x : K) : τ.toRingHom (algebraMap K L x) = v x :=
    (he (algebraMap K E x)).trans (hσ x)
  have le : E ≤ realPart τ.toRingHom v ht := by
    refine iSup_le fun i x hx => ?_
    exact h i v hv (τ.toRingHom.comp (F i).val.toRingHom) ht ⟨x,hx⟩
  intro x
  rw [← he x]
  exact le x.property

variable (K L) (R : Set (K →+* ℝ))

def splitField : IntermediateField K L :=
  ⨆ E : {E : IntermediateField K L // Normal K E ∧ RealSplit R E}, E.val

instance splitField_normal : Normal K (splitField K L R) := by
  unfold splitField
  exact @IntermediateField.normal_iSup K L _ _ _ _ _ (fun i => i.property.1)

theorem splitField_split : RealSplit R (splitField K L R) :=
  RealSplit.iSup fun i => i.property.2

omit [Algebra.IsAlgebraic K L] in
theorem le_splitField (E : IntermediateField K L) [Normal K E] (h : RealSplit R E) :
    E ≤ splitField K L R :=
  le_iSup (fun F : {F : IntermediateField K L // Normal K F ∧ RealSplit R F} => F.val)
    ⟨E,inferInstance,h⟩

variable [IsGalois K L]
omit [Algebra.IsAlgebraic K L] in
theorem splitField_generated {d : ℕ} (h : GeneratedBy Gal(L/K) d) :
    GeneratedBy Gal(splitField K L R/K) d :=
  h.quotient _ (InfiniteGalois.restrictNormalHom_continuous (splitField K L R))
    (AlgEquiv.restrictNormalHom_surjective L)

end Tame
end
