module
public import Harbater.LocalComparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1800000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : CRep R G}
local notation "Γ" => Multiplicative ZHat
variable {d : G →ₜ* Γ} {j : Γ →ₜ* G}

def fixed (M : CRep R G) (d : G →ₜ* Γ) : Submodule R M where
  carrier := {x | ∀ i ∈ d.ker, M.ρ i x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add,hx i hi,hy i hi]
  smul_mem' := by
    intro a x hx i hi
    rw [map_smul,hx i hi]

omit [IsTopologicalGroup G] in
lemma fixed_stable : M.Stable (fixed M d) := by
  intro g x hx i hi
  have e := hx (g⁻¹*i*g) (by
    change d i = 1 at hi
    change d _ = 1
    rw [map_mul,map_mul,map_inv,hi,mul_one,inv_mul_cancel])
  change M.ρ i (M.ρ g x) = M.ρ g x
  calc
    _ = M.ρ (i*g) x := by rw [map_mul,mul_apply_eq_comp]
    _ = _ := by
      rw [show i*g = g*(g⁻¹*i*g) by group,map_mul,mul_apply_eq_comp,e]

abbrev residue (M : CRep R G) (d : G →ₜ* Γ) (j : Γ →ₜ* G) : CRep R Γ :=
  (M.subrep (fixed M d) fixed_stable).res j

omit [IsTopologicalGroup G] in
lemma rho_residue (split : ∀ t, d (j t) = t) (g : G) (x : residue M d j) :
    M.ρ g x.val = ((residue M d j).ρ (d g) x).val := by
  have e := x.prop ((j (d g))⁻¹*g) (by
    change d _ = 1
    rw [map_mul,map_inv,split,inv_mul_cancel])
  calc
    _ = M.ρ (j (d g) * ((j (d g))⁻¹*g)) x.val := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul,mul_apply_eq_comp,e]; rfl



omit [IsTopologicalGroup G] in
/-- Given the splitting of a procyclic quotient, vary the principal
cocycles modulo inertia invariants and inflate all unramified cocycles.
Their sums give |M| distinct cocycles vanishing on B. -/
lemma local_family [Finite M] [DiscreteTopology M] (split : ∀ t, d (j t) = t)
    {B : Subgroup G} (hB : B ≤ d.ker) (triv : ∀ g ∈ B, ∀ x : M, M.ρ g x = x) :
    ∃ f : M → M.Z1, Injective f ∧ ∀ x g, g ∈ B → f x g = 0 := by
  let A := residue M d j
  let Q := fixed M d
  let rep (x : M) : M := (Q.mkQ x).out
  have modQ (x : M) : Submodule.Quotient.mk (p := Q) (rep x) = Q.mkQ x :=
    Submodule.Quotient.mk_out _
  let u (x : M) : A := ⟨x - rep x,(Submodule.Quotient.eq Q).mp (modQ x).symm⟩
  let : Finite A := inferInstanceAs (Finite ↥Q)
  let : DiscreteTopology A := inferInstanceAs (DiscreteTopology ↥Q)
  choose c hc using fun x => A.bijective_Z1_gen.2 (u x)
  let a (x : M) : M.Z1 := Z1.mk (fun g => (c x (d g)).val)
    (continuous_subtype_val.comp ((c x).continuous.comp d.continuous)) (by
      intro g h
      rw [map_mul,Z1.mul,rho_residue split]
      rfl)
  have van (x : M) (i : G) (hi : i ∈ d.ker) : a x i = 0 := by
    change d i = 1 at hi
    change (c x (d i)).val = 0
    rw [hi,Z1.one]
    rfl
  refine ⟨fun x => a x + M.coboundary (rep x),?_,?_⟩
  · intro x y h
    have hrep : rep x = rep y := by
      have hq : rep x - rep y ∈ Q := by
        intro i hi
        have e := DFunLike.congr_fun h i
        change (a x + M.coboundary (rep x)) i = (a y + M.coboundary (rep y)) i at e
        rw [Z1.add_apply,Z1.add_apply,van _ _ hi,van _ _ hi,zero_add,zero_add,
          coboundary_apply,coboundary_apply] at e
        rw [map_sub]
        calc
          _ = (M.ρ i (rep x) - rep x) - (M.ρ i (rep y) - rep y) + (rep x - rep y) := by abel
          _ = _ := by rw [e,sub_self,zero_add]
      have e := (Submodule.Quotient.eq Q).mpr hq
      rw [modQ,modQ] at e
      exact congrArg Quotient.out e
    change a x + M.coboundary (rep x) = a y + M.coboundary (rep y) at h
    rw [hrep] at h
    have e := DFunLike.congr_fun (add_right_cancel h) (j ZHat.gen)
    change (c x (d (j ZHat.gen))).val = (c y (d (j ZHat.gen))).val at e
    rw [split] at e
    have eu := (hc x).symm.trans ((show Z1.eval ZHat.gen (c x) = Z1.eval ZHat.gen (c y)
      from Subtype.ext e).trans (hc y))
    have ev : x - rep x = y - rep y := congrArg Subtype.val eu
    rw [hrep] at ev
    exact sub_left_inj.mp ev
  · intro x i hi
    rw [Z1.add_apply,van _ _ (hB hi),coboundary_apply,triv _ hi,sub_self,zero_add]

#print axioms local_family

end Harbater.Relations
