module
public import Tame.MonolithLift

@[expose] public section

/-! Gaschütz counting, first for lifts constrained to a given subgroup. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

variable (N : Subgroup G) (x y : Fin m → G) (H : Subgroup G)

abbrev Inside := {a : Fin m → N // span (liftTuple N x a) ≤ H}
abbrev Onto := {a : Fin m → N // span (liftTuple N x a) = H}

lemma span_le {H : Subgroup G} (x : Fin m → G) :
    span x ≤ H ↔ ∀ i, x i ∈ H := by
  constructor
  · exact fun h i => h (mem_span x i)
  · intro h
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i,rfl⟩
    exact h i

lemma shift_inside (a : Inside N x H) (b : Inside N y H) (c : Inside N x H) :
    span (liftTuple N y (c.val * a.val⁻¹ * b.val)) ≤ H := by
  rw [span_le]
  intro i
  have t := H.mul_mem (H.mul_mem ((span_le _).mp c.property i)
    (H.inv_mem ((span_le _).mp a.property i))) ((span_le _).mp b.property i)
  change ((c.val i : G) * (a.val i : G)⁻¹ * (b.val i : G)) * y i ∈ H
  unfold liftTuple at t
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using t

def shiftEquiv (a : Inside N x H) (b : Inside N y H) :
    Inside N x H ≃ Inside N y H where
  toFun c := ⟨_,shift_inside N x y H a b c⟩
  invFun c := ⟨_,shift_inside N y x H b a c⟩
  left_inv c := Subtype.ext (by
    change c.val * a.val⁻¹ * b.val * b.val⁻¹ * a.val = c.val
    group)
  right_inv c := Subtype.ext (by
    change c.val * b.val⁻¹ * a.val * a.val⁻¹ * b.val = c.val
    group)

variable [N.Normal]

lemma inside_iff (hx : span x ⊔ N = ⊤) : Nonempty (Inside N x H) ↔ H ⊔ N = ⊤ := by
  constructor
  · rintro ⟨⟨a,ha⟩⟩
    refine top_unique (hx.symm.le.trans (sup_le ?_ le_sup_right))
    rw [span_le]
    intro i
    have e : liftTuple N x a i ∈ H ⊔ N := (le_sup_left : H ≤ H ⊔ N) ((span_le _).mp ha i)
    have d : (a i : G) ∈ H ⊔ N := (le_sup_right : N ≤ H ⊔ N) (a i).property
    simpa only [liftTuple, inv_mul_cancel_left] using (H ⊔ N).mul_mem ((H ⊔ N).inv_mem d) e
  · intro he
    have q (i : Fin m) : ∃ n : N, (n : G) * x i ∈ H := by
      obtain ⟨z,hz,b,hb,e⟩ := mem_sup_of_normal_left.mp
        (show x i ∈ N ⊔ H by rw [sup_comm,he]; exact mem_top _)
      refine ⟨⟨z⁻¹,N.inv_mem hz⟩,?_⟩
      change z⁻¹ * x i ∈ H
      rw [← e,inv_mul_cancel_left]
      exact hb
    choose a ha using q
    exact ⟨a,(span_le _).mpr ha⟩

theorem inside_card (hx : span x ⊔ N = ⊤) (hy : span y ⊔ N = ⊤) :
    Nat.card (Inside N x H) = Nat.card (Inside N y H) := by
  by_cases h : H ⊔ N = ⊤
  · exact Nat.card_congr (shiftEquiv N x y H ((inside_iff N x H hx).mpr h).some
      ((inside_iff N y H hy).mpr h).some)
  have : IsEmpty (Inside N x H) := not_nonempty_iff.mp (mt (inside_iff N x H hx).mp h)
  have : IsEmpty (Inside N y H) := not_nonempty_iff.mp (mt (inside_iff N y H hy).mp h)
  exact Nat.card_congr (Equiv.equivOfIsEmpty _ _)

end Tame.Lifting
