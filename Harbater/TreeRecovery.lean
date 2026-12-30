module
public import Harbater.TreeConjugation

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

variable [Finite Ω] [IsSimpleGroup S] (T : Tree x t) (h : ¬ IsMulCommutative S)

lemma tree_entry (b : Fin T.count → d.inside) (e : Arcs m Ω) (he : e ∈ T.B) :
    d.split (d.adjust T h b e.1) e.2 = 1 := by
  rw [adjust,MulEquiv.apply_symm_apply]
  change (d.identifyInside h).symm (d.weights T b e) = 1
  rw [show d.weights T b e = 1 by simp [weights,he],map_one]

lemma tree_recovery (n : d.RootKernel) (b : Fin T.count → d.inside)
    (e : Arcs m Ω) (he : e ∈ T.B) :
    d.split (rotate x n.val (d.adjust T h b) e.1) e.2 =
      d.split n.val e.2 * (d.split n.val ((x e.1)⁻¹ • e.2))⁻¹ := by
  rw [rotate,map_mul,map_mul,map_inv,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,
    d.tree_entry T h b e he,mul_one,d.compatible,T.flat e he,map_one]
  rfl

/-- All vertex changes with root value one give distinct lifts, even when
the generating labels on the complementary edges vary. -/
lemma root_injective :
    Injective (fun z : d.RootKernel × GeneratesAbove d.inside (d.raw T) =>
      d.changeRoot (d.extendLabel T h z.2) z.1) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ he
  have q : rotate x u.val (d.adjust T h a.val) =
      rotate x v.val (d.adjust T h b.val) := congrArg Subtype.val he
  have same : u = v := by
    apply Subtype.ext
    apply d.split.injective
    funext i
    refine T.connected (fun j => d.split u.val j = d.split v.val j)
      ((d.root_split u).trans (d.root_split v).symm) ?_ i
    intro e edge ih
    have eq := congrArg (fun x : N => d.split x e.2) (congrFun q e.1)
    rw [d.tree_recovery T h u _ e edge,d.tree_recovery T h v _ e edge,ih] at eq
    exact mul_right_cancel eq
  subst v
  apply congrArg (Prod.mk u)
  apply Subtype.ext
  apply d.adjust_inj T h
  funext j
  have eq := congrFun q j
  unfold rotate at eq
  exact mul_left_cancel (mul_right_cancel eq)

end Factors

end Tame.Lifting
