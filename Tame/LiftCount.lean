module
public import Tame.SectionCocycle
public import Mathlib.GroupTheory.Solvable

@[expose] public section

/-! A surjection from cocycles onto all lifts whose image induces
the full action on the minimal normal subgroup. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

variable (N : Subgroup G) [N.Normal] {x : Fin m → G}

def Good (x : Fin m → G) (a : Fin m → N) : Prop :=
  FullAction N (span (liftTuple N x a))

theorem realize [Finite G] (h : m < Group.rank G) (hc : IsChief N) (hx : Projects N x)
    {a} (ha : Good N x a) :
    ∃ c : Z1 (MulAut.conjNormal (H := N)), ∀ i, c.val (x i) = a i := by
  let H := span (liftTuple N x a)
  have hne : H ≠ ⊤ := fun e => h.not_ge (rank_le_iff.mpr ⟨_,e⟩)
  have hp := projects_sup N (lift_projects N hx a)
  have hd := disjoint_chief hc hp hne ha
  obtain ⟨c,hc⟩ := complement_cocycle hp hd
  exact ⟨c,fun i => unique_displacement hd (hc (x i)) (mem_span (liftTuple N x a) i)⟩

theorem good_count [Finite G] (h : m < Group.rank G) (hc : IsChief N) (hx : Projects N x) :
    Nat.card {a // Good N x a} ≤ Nat.card (Z1 (MulAut.conjNormal (H := N))) := by
  choose c he using fun a : {a // Good N x a} => realize N h hc hx a.property
  refine Nat.card_le_card_of_injective c ?_
  intro a b e
  apply Subtype.ext
  funext i
  rw [← he a i, ← he b i,e]

/-- This case does not use any finite simple group theorem. -/
theorem abelian_count [Finite G] [IsMulCommutative N] (h : m < Group.rank G) (hc : IsChief N)
    (hq : Group.rank (G ⧸ N) ≤ m) :
    Nat.card N ^ m ≤ Nat.card (Z1 (MulAut.conjNormal (H := N))) := by
  obtain ⟨x,hx⟩ := (projects_iff N).mp hq
  let f (a : Fin m → N) : {a // Good N x a} :=
    ⟨a,fullAction_abelian (projects_sup N (lift_projects N hx a))⟩
  have hf : Injective f := fun _ _ e => congrArg Subtype.val e
  refine le_trans ?_ (good_count N h hc hx)
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective f hf

theorem chief_abelian [Group.IsSolvable G] (hc : IsChief N) : IsMulCommutative N := by
  have e := Group.IsSolvable.commutator_lt_of_ne_bot hc.1
  exact Subgroup.commutator_self_eq_bot_iff.mp ((hc.2 _ inferInstance e.le).resolve_right e.ne)

end Tame.Lifting
