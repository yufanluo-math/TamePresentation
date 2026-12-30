module
public import Tame.ChiefImage
public import Tame.RankInduction

@[expose] public section

/-! Reduction to a lifting count only for groups with a unique
minimal normal subgroup, required to be nonabelian. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

abbrev GeneratesAbove (N : Subgroup G) (x : Fin m → G) :=
  {a : Fin m → N // span (liftTuple N x a) = ⊤}

def UniqueChief (N : Subgroup G) : Prop :=
  ∀ A : Subgroup G, ∀ (_ : A.Normal), A ≠ ⊥ → N ≤ A

/-- A restricted finite-group input. The exponent loses one, sufficient
for a uniform rank inequality. -/
def MonolithLifts : Prop :=
  ∀ (L : Type u) [Group L] [Finite L] (A : Subgroup L) [A.Normal],
    UniqueChief A → ¬ IsMulCommutative A →
    ∀ m : ℕ, 2 ≤ m → ∀ x : Fin m → L, span x ⊔ A = ⊤ →
      Nat.card A ^ (m-1) ≤ Nat.card (GeneratesAbove A x)

variable {N : Subgroup G} [N.Normal] {x : Fin m → G}

lemma ad_projects (h : Projects N x) : span (ad N ∘ x) ⊔ inn N = ⊤ := by
  rw [← map_span, inn, ← Subgroup.map_sup, projects_sup N h, map_top_of_surjective _ (ad_onto N)]

lemma good_of_ad {a : Fin m → N}
    (h : span (liftTuple (inn N) (ad N ∘ x) ((ad N).subgroupMap N ∘ a)) = ⊤) :
    Good N x a := by
  have e : (span (liftTuple N x a)).map (ad N) = ⊤ := by
    rw [map_span]
    have k : ad N ∘ liftTuple N x a = liftTuple (inn N) (ad N ∘ x) ((ad N).subgroupMap N ∘ a) := by
      funext i
      change ad N ((a i : G) * x i) = ad N (a i) * ad N (x i)
      rw [map_mul]
    rw [k,h]
  intro g
  obtain ⟨b,hb,hg⟩ := (show ad N g ∈ (span (liftTuple N x a)).map (ad N)
    from e.symm ▸ mem_top _)
  refine ⟨b,hb,fun n hn => ?_⟩
  have t := DFunLike.congr_fun (congrArg Subtype.val hg.symm) (⟨n,hn⟩ : N)
  exact congrArg Subtype.val t

lemma count_ad (hc : IsChief N) (ha : ¬ IsMulCommutative N) (x : Fin m → G) [Finite G] :
    Nat.card (GeneratesAbove (inn N) (ad N ∘ x)) ≤ Nat.card {a // Good N x a} := by
  let e := identify N hc ha
  have k (a : Fin m → inn N) : (ad N).subgroupMap N ∘ (e.symm ∘ a) = a := by
    funext i
    exact e.apply_symm_apply _
  let f (a : GeneratesAbove (inn N) (ad N ∘ x)) : {a // Good N x a} :=
    ⟨e.symm ∘ a.val,good_of_ad (by rw [k]; exact a.property)⟩
  refine Nat.card_le_card_of_injective f ?_
  intro a b h
  apply Subtype.ext
  funext i
  exact e.symm.injective (congrFun (congrArg Subtype.val h) i)

theorem nonabelian_step [Finite G] (h : m < Group.rank G) (hm : 2 ≤ m)
    (hc : IsChief N) (ha : ¬ IsMulCommutative N) (hq : Group.rank (G ⧸ N) ≤ m)
    (hL : MonolithLifts.{u}) : Abundant G (m-1) := by
  obtain ⟨x,hx⟩ := (projects_iff N).mp hq
  have := N.nontrivial_iff_ne_bot.mpr hc.1
  refine ⟨N,inferInstance,inferInstance,inferInstance,MulAut.conjNormal,?_⟩
  have u : UniqueChief (inn N) := fun A _ h => monolith N hc A h
  refine le_trans ?_ ((count_ad hc ha x).trans (good_count N h hc hx))
  rw [Nat.card_congr (identify N hc ha).toEquiv]
  exact hL (AdGroup N) (inn N) u (inn_nonabelian N hc ha) _ hm _ (ad_projects hx)

end Tame.Lifting
