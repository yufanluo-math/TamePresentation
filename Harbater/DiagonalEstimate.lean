module
public import Harbater.DiagonalCode

@[expose] public noncomputable section
namespace Tame.Lifting
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

theorem compressed_fiber [Finite G] [Finite S] [IsSimpleGroup S] [Finite Ω]
    (p : SimplePair.{u}) (ha : ¬ IsMulCommutative S) (hx : Projects N x)
    (hm : 4 ≤ m) (hr : m < Group.rank G) (B : Set Ω) :
    Nat.card (d.Fiber x B) ≤ Nat.card S ^ ((m-1) * Nat.card Ω) := by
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
  let f (a : d.Fiber x B) : (Omitted (d.point J) → MulAut S) × (Fin m → d.Classes J → S) :=
    (fun i => β a i.val,fun j q => d.split (a.val.val.val j) (d.point J q))
  have inj : Injective f := by
    intro a b e
    have same : β a = β b := by
      funext i
      by_cases hi : i ∈ Set.range (d.point J)
      · obtain ⟨q,rfl⟩ := hi
        exact (d.fixed_label J _ (hβ a) (onto a) q).trans
          (d.fixed_label J _ (hβ b) (onto b) q).symm
      · exact congrFun (congrArg Prod.fst e) ⟨i,hi⟩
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
  have half : Nat.card (d.Classes J) * 2 ≤ Nat.card Ω :=
    half_image _ (d.no_singletons (cover a₀) dup)
  have hcard := omitted_card (d.point_injective J)
  refine (Nat.card_le_card_of_injective f inj).trans ?_
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fun,Nat.card_fin]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (count_aut _ p)
    (Nat.card (Omitted (d.point J))))).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,mul_comm _ m]
  exact Nat.pow_le_pow_right Nat.card_pos (diag_exponent hm hcard half)

theorem compressed_count [Finite G] [Finite S] [IsSimpleGroup S] [Finite Ω]
    (p : SimplePair.{u}) (ha : ¬ IsMulCommutative S) (hx : Projects N x)
    (hm : 4 ≤ m) (hr : m < Group.rank G) :
    Nat.card (d.Diagonal x) ≤ 2 ^ Nat.card Ω * Nat.card S ^ ((m-1) * Nat.card Ω) := by
  obtain ⟨B,hB⟩ := exists_large_fiber fun a : d.Diagonal x => d.block (d.subgroup a.val)
  rw [card_sets] at hB
  exact hB.trans (Nat.mul_le_mul_left _ (d.compressed_fiber p ha hx hm hr B))

theorem two_points [Finite G] [Finite S] [IsSimpleGroup S] [Finite Ω]
    (ha : ¬ IsMulCommutative S) (hx : Projects N x) (hr : m < Group.rank G)
    (a : d.Diagonal x) : 2 ≤ Nat.card Ω := by
  let J := d.subgroup a.val
  have hp : J ≠ ⊤ := fun eq => hr.not_ge (rank_le_iff.mpr ⟨_,eq⟩)
  have cover : J ⊔ N = ⊤ := d.projects_subgroup hx _
  have dup := d.collision ha a.val.property cover a.property hp
  have half : Nat.card (d.Classes J) * 2 ≤ Nat.card Ω :=
    half_image _ (d.no_singletons cover dup)
  have : Nonempty (d.Classes J) := ⟨d.cls J t.pt⟩
  have h := Nat.card_pos (α:=d.Classes J)
  omega

#print axioms compressed_count

end Factors

end Tame.Lifting
