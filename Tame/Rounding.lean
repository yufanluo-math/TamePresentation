module
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
Rounding a finite joint table. Retain whole blocks inside each cell.
An extension of a partial permutation assigns the surplus. Both
marginals are kept exactly uniform. No integrality of the transport
polytope is required.
-/

namespace Tame.Rounding
open Function

variable {Ω A C T : Type*}

theorem embed_of_le [Finite Ω] [Finite A] (h : Nat.card Ω ≤ Nat.card A) :
    Nonempty (Ω ↪ A) := by
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite A
  exact Embedding.nonempty_of_card_le (by simpa only [Nat.card_eq_fintype_card] using h)

/-- Extend an injection between two equicardinal ambient spaces. -/
theorem extend_pair [Finite Ω] [Finite A] [Finite T] (h : Nat.card Ω = Nat.card A)
    (f : T ↪ Ω) (g : T ↪ A) : ∃ e : Ω ≃ A, ∀ i, e (f i) = g i := by
  obtain ⟨e⟩ := Finite.card_eq.mp h
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ f) g
    (e.injective.comp f.injective) g.injective
  exact ⟨e.trans σ, hσ⟩

abbrev Fib (r : Ω → A) (a : A) := {x : Ω // r x = a}

theorem indexed_embedding [Finite Ω] [Finite A] {r : Ω → A}
    {n : ℕ} (h : ∀ a, Nat.card (Fib r a) ≤ n) :
    ∃ e : Ω ↪ A × Fin n, ∀ x, (e x).1 = r x := by
  classical
  let f (a : A) := Classical.choice (embed_of_le (show Nat.card (Fib r a) ≤ Nat.card (Fin n)
    by rw [Nat.card_fin]; exact h a))
  refine ⟨⟨fun x => (r x, f (r x) ⟨x, rfl⟩), ?_⟩, fun _ => rfl⟩
  intro x y he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hh (b c : A) (hx : r x = b) (hy : r y = c) (hbc : b = c)
      (he : f b ⟨x,hx⟩ = f c ⟨y,hy⟩) : x = y := by
    cases hbc
    exact congrArg Subtype.val ((f b).injective he)
  exact hh _ _ rfl rfl h₁ h₂

/-- A balanced finite map, written without probabilities. -/
def Uniform (r : Ω → A) : Prop :=
  ∀ a : A, Nat.card (Fib r a) * Nat.card A = Nat.card Ω

variable [Finite Ω] [Nonempty Ω] [Finite T] [Finite A]

theorem fill {r : Ω → A} (hr : Uniform r) {k n : ℕ}
    (hk : Nat.card A * n = k) (ι : T ↪ Fin k) (a : T → A)
    (j : T × Ω ↪ Ω × Fin k) (hj : ∀ v, r (j v).1 = a v.1) :
    ∃ e : Fin k ≃ A × Fin n, ∀ t, (e (ι t)).1 = a t := by
  have cap (x : A) : Nat.card (Fib a x) ≤ n := by
    let f : Fib a x × Ω → Fib r x × Fin k := fun v =>
      (⟨(j (v.1.1,v.2)).1, (hj _).trans v.1.2⟩,(j (v.1.1,v.2)).2)
    have hf : Injective f := by
      rintro ⟨⟨u,hu⟩,z⟩ ⟨⟨v,hv⟩,w⟩ h
      have he : j (u,z) = j (v,w) :=
        congrArg (fun t : Fib r x × Fin k => (t.1.val,t.2)) h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (j.injective he)
      rfl
    have h := Nat.card_le_card_of_injective _ hf
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, ← hk, ← mul_assoc, hr x, mul_comm _ n] at h
    exact Nat.le_of_mul_le_mul_right h Nat.card_pos
  obtain ⟨g,hg⟩ := indexed_embedding cap
  obtain ⟨e,he⟩ := extend_pair (by rw [Nat.card_fin, Nat.card_prod, Nat.card_fin, hk]) ι g
  exact ⟨e, fun t => by rw [he, hg]⟩

noncomputable def parts (r : Ω → C) (k : ℕ) (c : C) := Nat.card (Fib r c) * k / Nat.card Ω

abbrev Good (r : Ω → C) (k : ℕ) := Σ c : C, Fin (parts r k c)

omit [Nonempty Ω] in
/-- Each retained table entry has a block of cardinality |Ω|. -/
theorem blocks (r : Ω → C) (k : ℕ) :
    ∃ j : Good r k × Ω ↪ Ω × Fin k, ∀ x, r (j x).1 = x.1.1 := by
  classical
  have h (c : C) : Nat.card (Fin (parts r k c) × Ω) ≤ Nat.card (Fib r c × Fin k) := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_prod, Nat.card_fin]
    exact Nat.div_mul_le_self _ _
  let f (c : C) := Classical.choice (embed_of_le (h c))
  let g (v : Good r k × Ω) : Ω × Fin k :=
    ((f v.1.1 (v.1.2,v.2)).1.val,(f v.1.1 (v.1.2,v.2)).2)
  have hg (v) : r (g v).1 = v.1.1 := (f _ _).1.property
  refine ⟨⟨g, ?_⟩, hg⟩
  rintro ⟨⟨a,u⟩,x⟩ ⟨⟨b,v⟩,y⟩ he
  have hab : a = b := (hg _).symm.trans ((congrArg (fun p => r p.1) he).trans (hg _))
  subst b
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  have eq : f a (u,x) = f a (v,y) := Prod.ext (Subtype.ext he₁) he₂
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((f a).injective eq)
  rfl

end Tame.Rounding
