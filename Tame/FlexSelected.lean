module
public import Tame.Precision

@[expose] public section

/-! A finite request is made before the digit width is chosen.
All labels use the same width and threshold-independent family of links. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Terminal Real Filter
namespace Tame.Aux
noncomputable section
open Tame.Precision
variable [Precision]

variable {ι : Type*} [DecidableEq ι] {N : ℕ}

variable [TapeTheory] {D : Script} (S : FS D) {d : ℝ}

theorem tree_to_rootFlex (hd : 0 < d)
    (p : Fin N → Bool → Link {x | (S.V d).Good x})
    (B H : S.State) (a : ι → S.State) (good : ι → Prop) [DecidablePred good]
    (tree : Blend ι) (ha : dist (tree.eval a) H ≤ 1/8)
    (hm : 9/10 ≤ tree.avg (fun i => if good i then 1 else 0))
    (h : ∀ᶠ q in cofinite, ∀ i ∈ leaves tree,
      Witness p (digit S d q B) (digit S d q (a i)) (√d/4)
        (if good i then d/100 else -(d/100)) (d/bank)) :
    ∀ᶠ q in cofinite, Witness p (digit S d q B) (digit S d q H)
      (√d/2) (d*(1/200)) (d/bank) := by
  filter_upwards [h,(tree_limit S hd a tree).eventually_le_const
    (by positivity : 0 < √d / 8)] with q hq he
  have hwin := selected (S.V d).lattice_good (√d/4) (d/bank) (d/100) (-(d/100))
    (digit S d q ∘ a) good tree hq
  apply hwin.adjust
  · have hnear := (digit_lip S hd q (tree.eval a) H).trans
      (mul_le_mul_of_nonneg_left ha (sqrt_nonneg d))
    have ht := (dist_triangle _ _ _).trans (add_le_add he hnear)
    linarith only [ht]
  · linarith only [mul_le_mul_of_nonneg_right hm hd.le,hd]

end
end Tame.Aux
