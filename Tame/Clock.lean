module
public import Tame.FiberSwap

@[expose] public section

/-! An explicit common normal form, on each fibre, for all the regular
permutations in Section 6. No choice of cycle decompositions is needed. -/

namespace Tame.Dyadic
noncomputable section
variable {G : Type*} [Group G] {d : Shape}

def rewind (c : G) : Space G d → Space G d
  | (.inl (a,x), .inl (y,z,b)) => (.inl (a, x * (c^z.val)⁻¹), .inl (y,z,b))
  | p => p

def unroll (c : G) : Equiv.Perm (Space G d) where
  toFun := rewind c
  invFun := rewind c⁻¹
  left_inv := by
    rintro ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩ <;> simp [rewind, inv_pow]
  right_inv := by
    rintro ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩ <;> simp [rewind, inv_pow]

def numbering (R : Subgroup G) (c : G) : Space G d ≃ Label G d × Index G d :=
  (unroll c).trans (swap R)

theorem numbering_fst {R : Subgroup G} {c : G} (hc : c ∈ R) (p : Space G d) :
    (numbering R c p).1 = read R p := by
  rcases p with ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩
  · change Sum.inl (a,mix R (x * (c ^ z.val)⁻¹) y) =
      (Sum.inl (a,mix R x y) : Label G d)
    rw [mix_mul R _ _ (R.inv_mem (R.pow_mem hc _))]
  all_goals rfl

theorem tick_pow [Finite G] (c : G) (z : Clock G) :
    c ^ (z + 1).val = c ^ z.val * c := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have h : z + 1 = ((z.val + 1 : ℕ) : Clock G) := by rw [Nat.cast_add, Nat.cast_one,
    ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast, pow_mod_natCard, pow_succ]

theorem rewind_tick [Finite G] (c : G) (p : Space G d) :
    rewind c (translate c 1 p) = translate 1 1 (rewind c p) := by
  rcases p with ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩ <;>
    simp [rewind, translate, tick_pow, mul_inv_rev, ← mul_assoc]

theorem swap_tick (R : Subgroup G) (p : Space G d) :
    swap R (translate 1 1 p) = translate 1 1 (swap R p) := by
  rcases p with ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩
  · change (Sum.inl (a,mix R (x*1) y), Sum.inl (mix R y (x*1),z+1,b)) =
      ((Sum.inl (a,(mix R x y)*1), Sum.inl (mix R y x,z+1,b)) : Space G d)
    rw [mul_one, mul_one]
  all_goals rfl

theorem numbering_tick [Finite G] (R : Subgroup G) (c : G) (p : Space G d) :
    numbering R c (translate c 1 p) = translate 1 1 (numbering R c p) := by
  change swap R (rewind c (translate c 1 p)) = translate 1 1 (swap R (rewind c p))
  rw [rewind_tick, swap_tick]

def identify (R S : Subgroup G) (c e : G) : Equiv.Perm (Space G d) :=
  (numbering R c).trans (numbering S e).symm

theorem identify_read {R S : Subgroup G} {c e : G} (hc : c ∈ R) (he : e ∈ S)
    (p : Space G d) : read S (identify R S c e p) = read R p := by
  rw [← numbering_fst he, ← numbering_fst hc]
  simp [identify]

theorem identify_tick [Finite G] (R S : Subgroup G) (c e : G) (p : Space G d) :
    identify R S c e (translate c 1 p) = translate e 1 (identify R S c e p) := by
  apply (numbering S e).injective
  rw [numbering_tick S e]
  simp [identify, numbering_tick]

end
end Tame.Dyadic
