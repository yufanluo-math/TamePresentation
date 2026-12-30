module
public import Tame.Forest
public import OAI.NumberTheory.ShaFiniteness.Assembly.Event

@[expose] public section

/-! A finite request is made before the digit width is chosen.
All labels use the same width and threshold-independent family of links. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Terminal Real Filter
namespace Tame.Aux
noncomputable section

variable {ι : Type*} [DecidableEq ι] {N : ℕ}

def leaves : Blend ι → Finset ι
  | .leaf a => {a}
  | .fork l r _ => leaves l ∪ leaves r

theorem narrow (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, d ≤ a i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    refine ⟨min d (a i),lt_min hd (ha _),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with h'|h'
    · subst j
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (h j h')

theorem selected {L : Type 1} [RankLat L] {dom : Set L} (hdom : IsSublattice dom)
    {p : Fin N → Bool → Link dom} {B : F L} (r e a b : ℝ)
    (f : ι → F L) (good : ι → Prop) [DecidablePred good] (tree : Blend ι)
    (hw : ∀ i ∈ leaves tree, Witness p B (f i) r (if good i then a else b) e) :
    let w := tree.avg (fun i => if good i then 1 else 0)
    Witness p B (tree.eval f) r (w*a+(1-w)*b) e := by
  induction tree with
  | leaf i =>
    have h := hw i (Finset.mem_singleton_self _)
    by_cases h' : good i <;> simpa [h'] using h
  | fork l k t hl hk =>
    have h := Witness.mix hdom (hl (fun i hi => hw i (Finset.mem_union_left _ hi)))
      (hk (fun i hi => hw i (Finset.mem_union_right _ hi))) t
    intro w
    apply h.adjust (by simp)
    dsimp only [w,Blend.avg]
    exact le_of_eq (by ring)

variable [TapeTheory] {D : Script} (S : FS D) {d : ℝ}

theorem tree_to_root (hd : 0 < d)
    (p : Fin N → Bool → Link {x | (S.V d).Good x})
    (B H : S.State) (a : ι → S.State) (good : ι → Prop) [DecidablePred good]
    (tree : Blend ι) (ha : dist (tree.eval a) H ≤ 1/8)
    (hm : 9/10 ≤ tree.avg (fun i => if good i then 1 else 0))
    (h : ∀ᶠ q in cofinite, ∀ i ∈ leaves tree,
      Witness p (digit S d q B) (digit S d q (a i)) (√d/4)
        (if good i then d/100 else -(d/100)) (d/10^100)) :
    ∀ᶠ q in cofinite, Witness p (digit S d q B) (digit S d q H)
      (√d/2) (d*(1/200)) (d/10^100) := by
  filter_upwards [h,(tree_limit S hd a tree).eventually_le_const
    (by positivity : 0 < √d / 8)] with q hq he
  have hwin := selected (S.V d).lattice_good (√d/4) (d/10^100) (d/100) (-(d/100))
    (digit S d q ∘ a) good tree hq
  apply hwin.adjust
  · have hnear := (digit_lip S hd q (tree.eval a) H).trans
      (mul_le_mul_of_nonneg_left ha (sqrt_nonneg d))
    have ht := (dist_triangle _ _ _).trans (add_le_add he hnear)
    linarith only [ht]
  · linarith only [mul_le_mul_of_nonneg_right hm hd.le,hd]

end
end Tame.Aux
