module
public import Tame.TameCriterion
public import Tame.Compositum

@[expose] public section

/-! Stability of the allowed ramification under embeddings and finite composita.
This argument uses the actual automorphism groups over different base fields. -/

open NumberField IsDedekindDomain IntermediateField
open scoped NumberField

namespace Tame

section Fixed
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Fixed field of one automorphism. -/
def fixedBy (σ : Gal(L/F)) : IntermediateField F L where
  carrier := {x | σ x = x}
  add_mem' {x y} hx hy := (map_add σ x y).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' {x y} hx hy := (map_mul σ x y).trans (congrArg₂ (· * ·) hx hy)
  zero_mem' := map_zero σ
  one_mem' := map_one σ
  algebraMap_mem' x := σ.commutes x
  inv_mem' x hx := (map_inv₀ σ x).trans (congrArg Inv.inv hx)

theorem eq_one_of_fixed_sup {ι : Type*} (f : ι → IntermediateField F L)
    (σ : Gal((⨆ i, f i : IntermediateField F L)/F))
    (h : ∀ (i : ι) (x : f i), σ (inclusion (le_iSup f i) x) = inclusion (le_iSup f i) x) :
    σ = 1 := by
  have he : (⨆ i, f i) ≤ IntermediateField.lift (fixedBy σ) := by
    refine iSup_le fun i x hx => ?_
    exact (mem_lift (inclusion (le_iSup f i) ⟨x,hx⟩)).mpr (h i ⟨x,hx⟩)
  apply AlgEquiv.ext
  intro x
  exact (mem_lift x).mp (he x.property)

end Fixed

variable {K E M L : Type*} [Field K] [Field E] [Field M] [Field L]
    [NumberField K] [NumberField E] [NumberField L] [Algebra K E] [IsGalois K E]

theorem fix_embedding [Algebra M L] {N : ℕ} (tame : TameOver K E N)
    (φ : E →+* L) {P : PrimePlace L} {σ : Gal(L/M)} (test : InertiaTest N P σ)
    (h : ∀ x : K, σ (φ (algebraMap K E x)) = φ (algebraMap K E x)) :
    ∀ y : E, σ (φ y) = φ y := by
  let _ : Algebra E L := φ.toAlgebra
  let _ : Algebra K L := (φ.comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let τ : Gal(L/K) := { σ.toRingEquiv with commutes' := h }
  have ht : InertiaTest N P τ := test.change_base (fun _ => rfl)
  have he : τ.restrictNormal E = 1 := kill_inertia tame (ht.restrict (E := E))
  intro y
  change τ (algebraMap E L y) = algebraMap E L y
  rw [← AlgEquiv.restrictNormal_commutes τ E y, he, AlgEquiv.one_apply]

variable (K) (S : Finset (PrimePlace K))

theorem composite_tameOver (s : Finset (TameLayer K S)) :
    letI : NumberField (composite K S s) := NumberField.of_module_finite K _
    TameOver K (composite K S s) (supportProduct S) := by
  let A := composite K S s
  let _ : NumberField A := NumberField.of_module_finite K _
  apply tameOver_of_kill
  intro P σ test
  let f : ↥s → IntermediateField K (AlgebraicClosure K) :=
    fun i => i.val.val.toIntermediateField
  apply eq_one_of_fixed_sup f σ
  intro i
  have hfi : FiniteDimensional K (f i) := i.val.val.finiteDimensional
  have hgi : IsGalois K (f i) := i.val.val.isGalois
  have hni : NumberField (f i) := NumberField.of_module_finite K _
  have ht : TameOver K (f i) (supportProduct S) :=
    admissible_tameOver S i.val.property
  let e : f i →ₐ[K] A := inclusion (le_iSup f i)
  exact fix_embedding ht e.toRingHom test fun x => by
    change σ (e (algebraMap K (f i) x)) = e (algebraMap K (f i) x)
    rw [e.commutes, σ.commutes]

end Tame
