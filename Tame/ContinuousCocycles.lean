module
public import Tame.RelativeBound

@[expose] public section

/-! Simultaneous descent of any finite family of continuous cocycles.
The coefficients have the discrete topology. -/
namespace Tame
open Function Filter
open scoped Topology
universe u v w
variable {G : Type u} {H : Type v} {A : Type w} [Group G] [Group H] [Group A]
    {ρ : G →* MulAut A} {ι : Type*}

/-- A finite family can be counted on any common quotient on which its
action and all its cocycles descend. -/
theorem descend_family (f : G →* H) (hf : Surjective f) (v : ι → Z1 ρ) (hv : Injective v)
    (hk : ∀ g ∈ f.ker, ρ g = 1 ∧ ∀ i, (v i).val g = 1) :
    ∃ σ : H →* MulAut A, Nonempty (ι ↪ Z1 σ) := by
  classical
  let s := surjInv hf
  have hs (y) : f (s y) = y := surjInv_eq hf y
  have same {x y : G} (e : f x = f y) :
      ρ x = ρ y ∧ ∀ i, (v i).val x = (v i).val y := by
    obtain ⟨a,b⟩ := hk (x⁻¹*y) (by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel])
    constructor
    · rwa [map_mul,map_inv,inv_mul_eq_one] at a
    · intro i
      have h := (v i).property x (x⁻¹*y)
      rw [mul_inv_cancel_left,b i,map_one,mul_one] at h
      exact h.symm
  let σ : H →* MulAut A :=
    { toFun y := ρ (s y)
      map_one' := ((same (x := s 1) (y := 1) (by rw [hs,map_one])).1).trans (map_one ρ)
      map_mul' y z :=
        ((same (x := s (y*z)) (y := s y*s z)
          (by rw [hs,map_mul,hs,hs])).1).trans (map_mul ρ _ _) }
  let d : ι → Z1 σ := fun i =>
    ⟨fun y => (v i).val (s y), fun y z =>
      ((same (x := s (y*z)) (y := s y*s z) (by rw [hs,map_mul,hs,hs])).2 i).trans
        ((v i).property _ _)⟩
  refine ⟨σ, ⟨⟨d,?_⟩⟩⟩
  intro i j e
  apply hv
  apply Subtype.ext
  funext x
  have u := (same (x := s (f x)) (y := x) (hs _)).2
  exact (u i).symm.trans ((congrFun (congrArg Subtype.val e) (f x)).trans (u j))

abbrev ContinuousZ1 [TopologicalSpace G] (ρ : G →* MulAut A) :=
  {v : Z1 ρ // IsLocallyConstant v.val}

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem galois_descend {ρ : Gal(L/K) →* MulAut A} (hρ : IsLocallyConstant ρ)
    [Finite ι] (v : ι ↪ ContinuousZ1 ρ) :
    ∃ (F : FiniteGaloisIntermediateField K L) (σ : Gal(F/K) →* MulAut A),
      Nonempty (ι ↪ Z1 σ) := by
  have h : ∀ᶠ g in 𝓝 (1 : Gal(L/K)), ρ g = 1 ∧ ∀ i, (v i).val.val g = 1 := by
    have e (i : ι) := (v i).property.eventually_eq (1 : Gal(L/K))
    simp only [Z1.eval_one] at e
    filter_upwards [hρ.eventually_eq 1,eventually_all.mpr e] with g hg hv
    exact ⟨hg.trans (map_one ρ),hv⟩
  obtain ⟨F,hF⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp h
  refine ⟨F,descend_family (AlgEquiv.restrictNormalHom F.toIntermediateField)
    (AlgEquiv.restrictNormalHom_surjective L) (fun i => (v i).val)
    (Subtype.val_injective.comp v.injective) ?_⟩
  rw [IntermediateField.restrictNormalHom_ker]
  exact fun _ hx => hF hx

end Tame
