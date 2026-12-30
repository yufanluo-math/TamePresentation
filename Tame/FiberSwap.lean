module
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
A uniform version of the regular part construction. Use a second copy of
the group to store the coordinate in the subgroup. Swapping these two
coordinates avoids any divisibility choices depending on the partition.
-/

namespace Tame.Dyadic

noncomputable section
variable {G : Type*} [Group G] (R : Subgroup G)

def split : G ≃ (G ⧸ R) × R := Subgroup.groupEquivQuotientProdSubgroup

theorem split_fst (x : G) : (split R x).1 = (x : G ⧸ R) := rfl

def mix (x y : G) : G := (split R).symm ((split R x).1, (split R y).2)

theorem mix_mix (x y : G) : mix R (mix R x y) (mix R y x) = x := by
  simp [mix]

theorem mix_same (x y : G) : x⁻¹ * mix R x y ∈ R := by
  apply QuotientGroup.eq.mp
  rw [← split_fst R, ← split_fst R (mix R x y)]
  simp [mix]

theorem mix_mul (x y : G) {c : G} (hc : c ∈ R) :
    mix R (x * c) y = mix R x y := by
  unfold mix
  rw [split_fst R, split_fst R x, QuotientGroup.mk_mul_of_mem _ hc]

structure Shape where
  a : ℕ
  b : ℕ
  r : ℕ
  s : ℕ

variable (G) (d : Shape)
abbrev Clock := ZMod (Nat.card G)
abbrev Label := (Fin d.a × G) ⊕ Fin d.r
abbrev Index := (G × Clock G × Fin d.b) ⊕ Fin d.s
abbrev Space := Label G d × Index G d
variable {G d}

def swap (R : Subgroup G) : Equiv.Perm (Space G d) :=
  let f : Space G d → Space G d
    | (.inl (a,x), .inl (y,z,b)) => (.inl (a,mix R x y), .inl (mix R y x,z,b))
    | p => p
  have h : Function.Involutive f := by
    rintro ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩ <;> simp [f,mix_mix]
  h.toPerm f

def read (R : Subgroup G) (x : Space G d) : Label G d := (swap R x).1

def label : Label G d → G
  | .inl (_,x) => x
  | .inr _ => 1

def regular : Space G d → Prop
  | (.inl _, .inl _) => True
  | _ => False

def value (p : Space G d) := label p.1

theorem read_class (R : Subgroup G) (p : Space G d) :
    (value p)⁻¹ * label (read R p) ∈ R := by
  rcases p with ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩
  · exact mix_same R x y
  · change x⁻¹ * x ∈ R
    simp
  · change (1 : G)⁻¹ * 1 ∈ R
    simp
  · change (1 : G)⁻¹ * 1 ∈ R
    simp

def translate (c : G) (l : Clock G) : Space G d → Space G d
  | (.inl (a,x), .inl (y,z,b)) => (.inl (a,x*c), .inl (y,z+l,b))
  | p => p

theorem translate_twice (c e : G) (l k : Clock G) (p : Space G d) :
    translate e k (translate c l p) = translate (c*e) (l+k) p := by
  rcases p with ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩ <;> simp [translate, mul_assoc, add_assoc]

theorem translate_id (p : Space G d) : translate 1 0 p = p := by
  rcases p with ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩ <;> simp [translate]

def perm (c : G) (l : Clock G) : Equiv.Perm (Space G d) where
  toFun := translate c l
  invFun := translate c⁻¹ (-l)
  left_inv p := by rw [translate_twice, mul_inv_cancel, add_neg_cancel, translate_id]
  right_inv p := by rw [translate_twice, inv_mul_cancel, neg_add_cancel, translate_id]

theorem regular_translate (c : G) (l : Clock G) (p : Space G d) :
    regular (translate c l p) ↔ regular p := by
  rcases p with ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩ <;> rfl

theorem translated_value (c : G) (l : Clock G) (p : Space G d) (h : regular p) :
    value (translate c l p) = value p * c := by
  rcases p with ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩
  · rfl
  all_goals exact False.elim h

theorem fixed_translate (c : G) (l : Clock G) (p : Space G d) (h : ¬regular p) :
    translate c l p = p := by
  rcases p with ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩
  · exact False.elim (h trivial)
  all_goals rfl

theorem read_translate {c : G} (hc : c ∈ R) (l : Clock G) (p : Space G d) :
    read R (translate c l p) = read R p := by
  rcases p with ⟨⟨a,x⟩ | i, ⟨y,z,b⟩ | j⟩
  · change Sum.inl (a,mix R (x*c) y) = (Sum.inl (a,mix R x y) : Label G d)
    rw [mix_mul R x y hc]
  all_goals rfl

end
end Tame.Dyadic
