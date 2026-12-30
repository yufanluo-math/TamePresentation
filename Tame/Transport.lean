module
public import Tame.Rounding
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
Realization of the rounded table on an independent uniform register.
Both original readings may be reassigned on the discarded part only.
-/
namespace Tame.Rounding
open Function Set
variable {Ω A B C : Type*} [Finite Ω] [Nonempty Ω]

theorem good_le [Finite C] (f : Ω → C) (k : ℕ) :
    Nat.card (Good f k) ≤ k := by
  obtain ⟨j, _⟩ := blocks f k
  have h := Nat.card_le_card_of_injective _ j.injective
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, mul_comm (Nat.card Ω) k] at h
  exact Nat.le_of_mul_le_mul_right h Nat.card_pos

variable [Finite A] [Finite B]

def joint (x : Ω → A) (y : Ω → B) : Ω → A × B := fun u => (x u,y u)

theorem transport {x : Ω → A} {y : Ω → B} (hx : Uniform x) (hy : Uniform y)
    {k m n : ℕ} (hm : Nat.card A * m = k) (hn : Nat.card B * n = k) :
    ∃ (e : Ω × Fin k ≃ Fin k × Ω) (a : Fin k ≃ A × Fin m) (b : Fin k ≃ B × Fin n),
      Nat.card {p : Ω × Fin k //
        (x p.1, y p.1) ≠ ((a (e p).1).1, (b (e p).1).1)} +
        Nat.card (Good (joint x y) k) * Nat.card Ω ≤ k * Nat.card Ω := by
  classical
  let := Fintype.ofFinite (A × B)
  let z := joint x y
  obtain ⟨j,hj⟩ := blocks z k
  obtain ⟨ι⟩ := embed_of_le ((good_le z k).trans_eq (Nat.card_fin k).symm)
  obtain ⟨a,ha⟩ := fill hx hm ι (fun t => t.1.1) j (fun v => congrArg Prod.fst (hj v))
  obtain ⟨b,hb⟩ := fill hy hn ι (fun t => t.1.2) j (fun v => congrArg Prod.snd (hj v))
  let i : Good z k × Ω ↪ Fin k × Ω := ι.prodMap (Embedding.refl _)
  obtain ⟨e,he⟩ := extend_pair (Nat.card_congr (Equiv.prodComm _ _)) j i
  refine ⟨e,a,b,?_⟩
  let bad := {p : Ω × Fin k | (x p.1,y p.1) ≠ ((a (e p).1).1,(b (e p).1).1)}
  have dis : Disjoint bad (range j) := by
    rw [Set.disjoint_left]
    rintro _ hp ⟨v,rfl⟩
    apply hp
    rw [he]
    change z (j v).1 = ((a (ι v.1)).1,(b (ι v.1)).1)
    rw [hj,ha,hb]
  have h := Set.ncard_le_card (bad ∪ range j)
  rw [Set.ncard_union_eq dis, Set.ncard_range_of_injective j.injective,
    Nat.card_prod, Nat.card_prod, Nat.card_fin, mul_comm (Nat.card Ω) k] at h
  exact h

end Tame.Rounding
