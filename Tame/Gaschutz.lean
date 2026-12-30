module
public import Tame.GaschutzInside

@[expose] public section

/-! Counting form of Gaschütz's lifting lemma. The cardinality of
a generating fibre is independent of the generating tuple below it. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

variable (N : Subgroup G) (x y : Fin m → G) (H : Subgroup G)

abbrev Below (H : Subgroup G) := {K : Subgroup G // K ≤ H}

def bySpan : Inside N x H ≃ Σ K : Below H, Onto N x K.val where
  toFun a := ⟨⟨_,a.property⟩,a.val,rfl⟩
  invFun a := ⟨a.2.val,a.2.property.le.trans a.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨K,hK⟩,⟨a,ha⟩⟩
    dsimp at ha
    subst K
    rfl

lemma finite_below [Finite G] : Finite (Below H) := by
  have : Finite (Subgroup G) := Finite.of_injective (fun K : Subgroup G => (K : Set G))
    SetLike.coe_injective
  exact inferInstance

variable [N.Normal] [Finite G]

theorem onto_card (hx : span x ⊔ N = ⊤) (hy : span y ⊔ N = ⊤) (K : Subgroup G) :
    Nat.card (Onto N x K) = Nat.card (Onto N y K) := by
  classical
  have := finite_below K
  let _ := Fintype.ofFinite (Below K)
  let k : Below K := ⟨K,le_rfl⟩
  let f (z : Fin m → G) (D : Below K) := Nat.card (Onto N z D.val)
  have t := (Nat.card_congr (bySpan N x K)).symm.trans
    ((inside_card N x y K hx hy).trans (Nat.card_congr (bySpan N y K)))
  rw [Nat.card_sigma,Nat.card_sigma] at t
  change ∑ i, f x i = ∑ i, f y i at t
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ (f y) (Finset.mem_univ k)] at t
  have e : ∑ D ∈ Finset.univ.erase k, f x D = ∑ D ∈ Finset.univ.erase k, f y D := by
    refine Finset.sum_congr rfl fun D hD => ?_
    have smaller : Nat.card D.val < Nat.card K := by
      by_contra! h
      exact (Finset.mem_erase.mp hD).1 (Subtype.ext (Subgroup.eq_of_le_of_card_ge D.property h))
    exact onto_card hx hy D.val
  rw [e] at t
  exact add_left_cancel t
termination_by Nat.card K
decreasing_by exact smaller

theorem gaschutz (hx : span x ⊔ N = ⊤) (hy : span y ⊔ N = ⊤) :
    Nat.card (GeneratesAbove N x) = Nat.card (GeneratesAbove N y) :=
  onto_card N x y hx hy ⊤

end Tame.Lifting

