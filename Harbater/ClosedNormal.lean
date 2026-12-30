module
public import Harbater.FiniteNormal
public import Tame.Compactness
public import Mathlib.Topology.Algebra.ClopenNhdofOne

@[expose] public noncomputable section
namespace Harbater.Relations
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Tame Tame.Lifting Function Subgroup
universe u
variable {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {N : Subgroup F} [N.Normal] {r : ℕ}
variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
open Set

def ClosedNormally (N : Subgroup F) (r : ℕ) : Prop :=
  ∃ x : Fin r → F, (normalClosure (range x)).topologicalClosure = N

lemma closed_normal (hr : 0 < r) (h : Counts N r) (hc : IsClosed (N : Set F)) :
    ClosedNormally N r := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hc.isCompact
  let ι := OpenNormalSubgroup F
  have : Nonempty ι := ⟨{toSubgroup := ⊤, isOpen' := isOpen_univ}⟩
  let p := fun i : ι => QuotientGroup.mk' i.toSubgroup
  have hs (i : ι) := QuotientGroup.mk'_surjective i.toSubgroup
  have ht (i : ι) : Continuous (p i) := QuotientGroup.continuous_mk
  let t (x : Fin r → N) : Fin r → F := fun j => x j
  let U (i : ι) : Set (Fin r → N) :=
    {x | normalClosure (range (p i ∘ t x)) = N.map (p i)}
  have closedU (i : ι) : IsClosed (U i) := by
    let V := {u : Fin r → (F ⧸ i.toSubgroup) | normalClosure (range u) = N.map (p i)}
    have he : Continuous (fun x : Fin r → N => p i ∘ t x) :=
      continuous_pi fun a => (ht i).comp (continuous_subtype_val.comp (continuous_apply a))
    exact (isClosed_discrete V).preimage he
  have neU (i : ι) : (U i).Nonempty := by
    have ho : IsOpen ((p i).ker : Set F) := by
      rw [show (p i).ker = i.toSubgroup from QuotientGroup.ker_mk' _]
      exact i.toOpenSubgroup.isOpen
    obtain ⟨u,hu⟩ := finite_normal hr h (p i) (hs i) ho
    have ex (j : Fin r) : ∃ a : N, p i a = u j := by
      have ha : u j ∈ N.map (p i) := hu ▸ subset_normalClosure (mem_range_self j)
      obtain ⟨a,b,e⟩ := ha
      exact ⟨⟨a,b⟩,e⟩
    choose x hx using ex
    exact ⟨x,show normalClosure (range (p i ∘ t x)) = _ from (funext hx : p i ∘ t x = u).symm ▸ hu⟩
  have test (i : ι) (x : Fin r → N) : x ∈ U i ↔
      ∀ a ∈ N, ∃ b ∈ normalClosure (range (t x)), p i b = p i a := by
    change normalClosure _ = _ ↔ _
    rw [range_comp,← map_normalClosure _ _ (hs i)]
    have sub : normalClosure (range (t x)) ≤ N :=
      normalClosure_le_normal (by rintro _ ⟨j,rfl⟩;exact (x j).prop)
    constructor
    · exact fun e a ha => e.ge (mem_map_of_mem (p i) ha)
    · exact fun z => le_antisymm (map_mono sub) (by rintro _ ⟨a,ha,rfl⟩;exact z a ha)
  have mono {i k : ι} (hki : k ≤ i) : U k ⊆ U i := by
    intro x hx
    apply (test i x).mpr
    intro a ha
    obtain ⟨b,hb,e⟩ := (test k x).mp hx a ha
    refine ⟨b,hb,QuotientGroup.eq.mpr (hki (QuotientGroup.eq.mp e))⟩
  have dir : Directed (· ⊇ ·) U := fun i j => ⟨i ⊓ j,mono inf_le_left,mono inf_le_right⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    U dir neU (fun i => (closedU i).isCompact) closedU
  refine ⟨t x,le_antisymm (topologicalClosure_minimal _ (normalClosure_le_normal ?_) hc) ?_⟩
  · rintro _ ⟨j,rfl⟩
    exact (x j).prop
  intro a ha
  apply mem_closure_iff.mpr
  intro W op hw
  obtain ⟨i,hi⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (op.preimage (continuous_const.mul continuous_id : Continuous (fun z : F => a*z)))
    (show a*1 ∈ W from by simpa using hw)
  obtain ⟨b,hb,e⟩ := (test i x).mp (mem_iInter.mp hx i) a ha
  have hn := hi (QuotientGroup.eq.mp e.symm)
  change a * (a⁻¹*b) ∈ W at hn
  exact ⟨b,by simpa using hn,hb⟩

#print axioms closed_normal

end Harbater.Relations
