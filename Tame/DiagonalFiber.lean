module
public import Tame.LabelUniqueness

@[expose] public section

/-! Counting the exceptional lifts with prescribed distinguished block. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

abbrev subgroup (a : d.Choices x) : Subgroup G := span (liftTuple N x a.val)

abbrev Diagonal (x : Fin m → G) := {a : d.Choices x // d.subgroup a ⊓ N ≠ ⊥}
abbrev Fiber (x : Fin m → G) (B : Set Ω) :=
  {a : d.Diagonal x // d.block (d.subgroup a.val) = B}

lemma projects_subgroup (hx : Projects N x) (a : d.Choices x) :
    d.subgroup a ⊔ N = ⊤ := projects_sup N (lift_projects N hx a.val)

theorem diagonal_fiber [Finite G] [Finite S] [IsSimpleGroup S] [Finite Ω]
    (p : SimplePair.{u}) (ha : ¬ IsMulCommutative S) (hx : Projects N x)
    (hr : m < Group.rank G) (B : Set Ω) :
    Nat.card (d.Fiber x B) ≤ Nat.card S ^ (2 * Nat.card Ω + m * (Nat.card Ω / 2)) := by
  classical
  by_cases hne : Nonempty (d.Fiber x B)
  swap
  · have := not_nonempty_iff.mp hne
    simp
  obtain ⟨a₀⟩ := hne
  let U (a : d.Fiber x B) := d.subgroup a.val.val
  let J := U a₀
  have cover (a) : U a ⊔ N = ⊤ := d.projects_subgroup hx _
  have root (a) : d.block J = d.block (U a) := a₀.property.trans a.property.symm
  have onto (a) (i) : Surjective (d.restriction (U a) i) :=
    d.subdirect a.val.val.property (cover a) a.val.property i
  choose β hβ using fun a => d.encode J (cover a₀) (cover a) (root a) (onto a)
  let f (a : d.Fiber x B) : (Ω → MulAut S) × (Fin m → d.Classes J → S) :=
    (β a,fun j q => d.split (a.val.val.val j) (d.point J q))
  have inj : Injective f := by
    intro a b e
    have same : β a = β b := congrArg Prod.fst e
    have b' : d.Describes J (U b) (β a) := same.symm ▸ hβ b
    have he := d.same_intersection J ha (cover a₀) (cover a) (cover b) (root a) (root b)
      (onto a) (onto b) (hβ a) b'
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext j
    exact d.entry_unique J ha (hβ a) (onto a) he (x j) _ _
      (mem_span (liftTuple N x a.val.val.val) j) (mem_span (liftTuple N x b.val.val.val) j)
      (fun q => congrFun (congrFun (congrArg Prod.snd e) j) q)
  have hp : J ≠ ⊤ := fun eq => hr.not_ge (rank_le_iff.mpr ⟨_,eq⟩)
  have dup := d.collision ha a₀.val.val.property (cover a₀) a₀.val.property hp
  have half : Nat.card (d.Classes J) ≤ Nat.card Ω / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
      (half_image _ (d.no_singletons (cover a₀) dup))
  refine (Nat.card_le_card_of_injective f inj).trans ?_
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fun,Nat.card_fin,
    pow_add,mul_comm m (Nat.card Ω / 2),pow_mul,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (count_aut _ p) _)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right Nat.card_pos half) _)

theorem diagonal_count [Finite G] [Finite S] [IsSimpleGroup S] [Finite Ω]
    (p : SimplePair.{u}) (ha : ¬ IsMulCommutative S) (hx : Projects N x)
    (hr : m < Group.rank G) :
    Nat.card (d.Diagonal x) ≤ Nat.card S ^ (3 * Nat.card Ω + m * (Nat.card Ω / 2)) := by
  obtain ⟨B,hB⟩ := exists_large_fiber fun a : d.Diagonal x => d.block (d.subgroup a.val)
  rw [card_sets] at hB
  refine hB.trans ?_
  rw [show 3 * Nat.card Ω + m * (Nat.card Ω / 2) =
     Nat.card Ω + (2 * Nat.card Ω + m * (Nat.card Ω / 2)) by omega,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left Finite.one_lt_card _) (d.diagonal_fiber p ha hx hr B)

end Factors

end Tame.Lifting

