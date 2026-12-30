module
public import Harbater.ChiefCount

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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : CRep ℤ G}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {φ : H →ₜ* G}
open Tame Tame.Lifting Subgroup Filter Topology
variable {Q : Type} [Group Q] {I A : Subgroup Q} [I.Normal] [A.Normal] {f : H →* Q}

/-- Cardinal form of the second partial Euler characteristic bound
χ₂(G,M) ≤ (b+1) dim M for simple finite modules. -/
def EulerBound (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (b : ℕ) : Prop :=
  ∀ (M : CRep ℤ G) [Finite M] [DiscreteTopology M], SimpleModule M →
    Finite (M.H 2) ∧ Nat.card (M.H 2) ≤ Nat.card M.Z1 * Nat.card M ^ b

variable {b d : ℕ} [T2Space G]

lemma bounds_maps [CompactSpace H] (ht : GeneratedBy H d) (gen : GeneratedBy G d)
    (hs : Surjective φ) (bound : EulerBound G b) : Counts φ.ker (d+b) := by
  intro Q _ _ f hf ho A an ha _ ab comm
  let : (φ.ker.map f).Normal := Subgroup.Normal.map inferInstance f hf
  obtain ⟨M,dis,⟨L⟩⟩ := model_exists hs ho ab comm
  have : Finite M := Finite.of_equiv _ L.e
  have : Finite M.Z1 := finite_crossed gen
  obtain ⟨fin,bd⟩ := bound M (L.simple hf ha)
  have e := L.count ht hs ho (I:=φ.ker.map f) rfl
  apply le_of_mul_le_mul_right _ (Nat.card_pos (α:=M.Z1))
  refine e.trans ((Nat.mul_le_mul_right _ bd).trans ?_)
  rw [pow_add,Nat.card_congr L.e]
  exact le_of_eq (by ac_rfl)

lemma empty_presentation [CompactSpace G] [TotallyDisconnectedSpace G]
    (gen : GeneratedBy G 0) : Presents G 0 0 := by
  obtain ⟨p,hp,hs⟩ := epi gen
  have t := generates 0
  have e (x : Fin 0 → Fd 0) : Set.range x = ∅ := by ext y; simp
  rw [e,Subgroup.closure_empty] at t
  have eq : (⊥ : Subgroup (Fd 0)) = ⊤ := eq_top_iff.mpr
    (t ▸ (topologicalClosure_minimal _ le_rfl (show IsClosed ((⊥ : Subgroup (Fd 0)) : Set (Fd 0))
      from isClosed_singleton)))
  refine ⟨p,hp,hs,Fin.elim0,?_⟩
  rw [e,normalClosure_empty,t]
  exact le_antisymm (eq ▸ (bot_le : (⊥ : Subgroup (Fd 0)) ≤ p.ker)) le_top

theorem criterion [CompactSpace G] [TotallyDisconnectedSpace G]
    (gen : GeneratedBy G d) (bound : EulerBound G b) : Presents G d (d+b) := by
  by_cases z : d+b = 0
  · rw [z]
    have h : d = 0 := by omega
    subst d
    exact empty_presentation gen
  apply presents_of_counts gen (Nat.pos_of_ne_zero z)
  intro p c s
  exact bounds_maps (φ:=⟨p,c⟩) ⟨_,generates _⟩ gen s bound

#print axioms criterion

end Harbater.Relations
