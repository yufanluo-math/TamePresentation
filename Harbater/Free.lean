module
public import Harbater.ClosedNormal
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public noncomputable section
namespace Harbater.Relations
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Tame Function Subgroup ProfiniteGrp.ProfiniteCompletion
variable {d r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The profinite completion of the discrete free group. -/
abbrev Fd (d : ℕ) : ProfiniteGrp.{0} := completion (GrpCat.of (FreeGroup (Fin d)))

def unitMap (d : ℕ) : FreeGroup (Fin d) →* Fd d :=
  (eta (GrpCat.of (FreeGroup (Fin d)))).hom

def basis (d : ℕ) : Fin d → Fd d := unitMap d ∘ FreeGroup.of

theorem generates (d : ℕ) :
    (Subgroup.closure (Set.range (basis d))).topologicalClosure = ⊤ := by
  unfold basis
  rw [Set.range_comp,← MonoidHom.map_closure,FreeGroup.closure_range_of,Subgroup.map_top]
  apply eq_top_iff.mpr
  intro x _
  exact denseRange (GrpCat.of (FreeGroup (Fin d))) x

omit [T2Space G] in
theorem universal (x : Fin d → G) : ∃ f : Fd d →* G,
    Continuous f ∧ ∀ i, f (basis d i) = x i := by
  let P := ProfiniteGrp.of G
  let X := GrpCat.of (FreeGroup (Fin d))
  let j := GrpCat.ofHom (FreeGroup.lift x)
  let f := lift (G := X) (P := P) j
  refine ⟨f.hom.toMonoidHom,f.hom.continuous_toFun,fun i => ?_⟩
  have h := lift_eta (G := X) (P := P) j
  have e := congrArg (fun m => m.hom (FreeGroup.of i)) h
  exact e.trans (FreeGroup.lift_apply_of (f := x))

theorem epi (hg : GeneratedBy G d) : ∃ f : Fd d →* G, Continuous f ∧ Surjective f := by
  obtain ⟨x,hx⟩ := hg
  obtain ⟨f,hf,he⟩ := universal x
  have sub : Subgroup.closure (Set.range x) ≤ f.range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,he i⟩
  have h := topologicalClosure_minimal _ sub (isCompact_range hf).isClosed
  rw [hx] at h
  exact ⟨f,hf,MonoidHom.range_eq_top.mp (eq_top_iff.mpr h)⟩

def Presents (G : Type*) [Group G] [TopologicalSpace G] (d r : ℕ) : Prop :=
  ∃ π : Fd d →* G, Continuous π ∧ Surjective π ∧ ClosedNormally π.ker r

theorem presents_of_counts (h : GeneratedBy G d) (hr : 0 < r)
    (hc : ∀ π : Fd d →* G, Continuous π → Surjective π → Counts π.ker r) :
    Presents G d r := by
  obtain ⟨π,c,s⟩ := epi h
  exact ⟨π,c,s,closed_normal hr (hc π c s) (isClosed_eq c continuous_const)⟩

#print axioms universal
#print axioms presents_of_counts

end Harbater.Relations
