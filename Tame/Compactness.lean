module
public import Mathlib.GroupTheory.Rank
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section

/-!
Uniform numbers of generators in finite quotients. The index type may be
larger than the group. No compatibility between the chosen generators is assumed.
-/

open Function Set

namespace Tame

variable {G Q : Type*} [Group G] [Group Q] {d : ℕ}

theorem rank_le_iff_tuple [Finite Q] :
    Group.rank Q ≤ d ↔ ∃ u : Fin d → Q, Subgroup.closure (range u) = ⊤ := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs, htop⟩ := Group.rank_spec Q
    obtain ⟨e⟩ : Nonempty (↥s ↪ Fin d) :=
      Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_fin, hs]; exact h)
    refine ⟨extend e (fun x => x.val) (fun _ => 1), ?_⟩
    rw [eq_top_iff, ← htop]
    apply Subgroup.closure_mono
    intro x hx
    exact ⟨e ⟨x,hx⟩, e.injective.extend_apply _ _ _⟩
  · rintro ⟨u, hu⟩
    have ht : Subgroup.closure (↑(Finset.univ.image u) : Set Q) = ⊤ := by
      simpa only [Finset.coe_image, Finset.coe_univ, image_univ] using hu
    exact (Group.rank_le ht).trans (Finset.card_image_le.trans (by simp))

variable (G) [TopologicalSpace G] [IsTopologicalGroup G]

/-- Generation by the topological closure of the algebraic subgroup. -/
def GeneratedBy (d : ℕ) : Prop :=
  ∃ t : Fin d → G, (Subgroup.closure (range t)).topologicalClosure = ⊤

def TopologicallyFG : Prop := ∃ d : ℕ, GeneratedBy G d

variable {G}

theorem GeneratedBy.rank_le [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (h : GeneratedBy G d) (p : G →* Q) (hc : Continuous p) (hs : Surjective p) :
    Group.rank Q ≤ d := by
  obtain ⟨t, ht⟩ := h
  apply rank_le_iff_tuple.mpr
  refine ⟨p ∘ t, ?_⟩
  have h' := DenseRange.topologicalClosure_map_subgroup (f := p) hc hs.denseRange ht
  rw [MonoidHom.map_closure, ← range_comp] at h'
  refine eq_top_iff.mpr ?_
  have hl := (Subgroup.closure (range (p ∘ t))).topologicalClosure_minimal
    le_rfl (isClosed_discrete _)
  rwa [h'] at hl

/-- A directed separating system of finite quotients suffices, even if the index
set is not countable. Both compactness arguments are internal. -/
theorem generatedBy_of_finite_quotients [CompactSpace G]
    {ι : Type*} [Nonempty ι] {F : ι → Type*} [∀ i, Group (F i)] [∀ i, Finite (F i)]
    [∀ i, TopologicalSpace (F i)] [∀ i, DiscreteTopology (F i)]
    (p : ∀ i, G →* F i) (hc : ∀ i, Continuous (p i)) (hs : ∀ i, Surjective (p i))
    (refine_pair : ∀ i j, ∃ k, (p k).ker ≤ (p i).ker ∧ (p k).ker ≤ (p j).ker)
    (sep : ∀ x y : G, (∀ i, p i x = p i y) → x = y)
    (bd : ∀ i, Group.rank (F i) ≤ d) : GeneratedBy G d := by
  classical
  let U : ι → Set (Fin d → G) := fun i =>
    {t | Subgroup.closure (range (p i ∘ t)) = ⊤}
  have closedU (i) : IsClosed (U i) := by
    let V := {u : Fin d → F i | Subgroup.closure (range u) = ⊤}
    have h : Continuous (fun t : Fin d → G => p i ∘ t) :=
      continuous_pi fun a => (hc i).comp (continuous_apply a)
    exact (isClosed_discrete V).preimage h
  have neU (i) : (U i).Nonempty := by
    obtain ⟨u, hu⟩ := rank_le_iff_tuple.mp (bd i)
    choose t ht using fun a => hs i (u a)
    exact ⟨t, show Subgroup.closure (range (p i ∘ t)) = ⊤ by
      rw [show p i ∘ t = u from funext ht, hu]⟩
  have same {k i} (h : (p k).ker ≤ (p i).ker) {x y} (hxy : p k x = p k y) :
      p i x = p i y := by
    have he : x * y⁻¹ ∈ (p k).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
    have hz := h he
    rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hz
  have test (i) (t : Fin d → G) : t ∈ U i ↔
      ∀ x : G, ∃ y ∈ Subgroup.closure (range t), p i y = p i x := by
    change Subgroup.closure (range (p i ∘ t)) = ⊤ ↔ _
    rw [range_comp, ← MonoidHom.map_closure, eq_top_iff]
    constructor
    · exact fun h x => h (show p i x ∈ (⊤ : Subgroup (F i)) from trivial)
    · intro h a _
      obtain ⟨x, rfl⟩ := hs i a
      exact h x
  have mono {k i} (h : (p k).ker ≤ (p i).ker) : U k ⊆ U i := by
    intro t ht
    apply (test i t).mpr
    intro x
    obtain ⟨y, hy, he⟩ := (test k t).mp ht x
    exact ⟨y, hy, same h he⟩
  have dirU : Directed (· ⊇ ·) U := by
    intro i j
    obtain ⟨k, hki, hkj⟩ := refine_pair i j
    exact ⟨k, mono hki, mono hkj⟩
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    U dirU neU (fun i => (closedU i).isCompact) closedU
  refine ⟨t, eq_top_iff.mpr ?_⟩
  intro x _
  let H := (Subgroup.closure (range t)).topologicalClosure
  let V : ι → Set G := fun i => (H : Set G) ∩ {y | p i y = p i x}
  have closedV (i) : IsClosed (V i) :=
    (Subgroup.isClosed_topologicalClosure _).inter (isClosed_eq (hc i) continuous_const)
  have neV (i) : (V i).Nonempty := by
    obtain ⟨y, hy, he⟩ := (test i t).mp (mem_iInter.mp ht i) x
    exact ⟨y, Subgroup.le_topologicalClosure _ hy, he⟩
  have dirV : Directed (· ⊇ ·) V := by
    intro i j
    obtain ⟨k, hki, hkj⟩ := refine_pair i j
    exact ⟨k, fun _ hy => ⟨hy.1, same hki hy.2⟩, fun _ hy => ⟨hy.1, same hkj hy.2⟩⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    V dirV neV (fun i => (closedV i).isCompact) closedV
  have heq := sep y x fun i => (mem_iInter.mp hy i).2
  exact heq ▸ (mem_iInter.mp hy (Classical.arbitrary ι)).1

end Tame
