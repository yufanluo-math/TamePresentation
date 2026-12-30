module
public import OAI.NumberTheory.ShaFiniteness.Flags.Interval
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical

@[expose] public section

/-! Two overlapping gradings as one product with weight one half.
The cut map preserves meets in one argument whenever the argument
lies on the chain of the grading. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open Set
namespace Tame
noncomputable section
variable {L : Type 1} [RankLat L] {ι : Type} [Fintype ι]

structure Grading (ι : Type) [Fintype ι] (L : Type 1) [RankLat L] where
  lo : ι → L
  hi : ι → L
  le : ∀ i, lo i ≤ hi i
  mass : ∀ x, ∑ i, (len (x ⊓ hi i) - len (x ⊓ lo i)) = 2 * len x

namespace Grading
variable (G : Grading ι L)

instance fact (i : ι) : Fact (G.lo i ≤ G.hi i) := ⟨G.le i⟩
abbrev Part (i : ι) : Type 1 := Icc (G.lo i) (G.hi i)
def wt (_ : ι) : {r : ℝ // 0 < r} := ⟨1/2,by norm_num⟩
abbrev Parts := WProd G.Part wt

def slice (x : L) : G.Parts :=
  WProd.mk (fun i => ⟨G.lo i ⊔ (x ⊓ G.hi i),le_sup_left,sup_le (G.le i) inf_le_right⟩)

theorem value (x : L) (i : ι) : (G.slice x i : L) = G.lo i ⊔ (x ⊓ G.hi i) := rfl

theorem part_len (x : L) (i : ι) : len (G.slice x i) =
    len (x ⊓ G.hi i) - len (x ⊓ G.lo i) := by
  have h := len_val (G.lo i) (x ⊓ G.hi i)
  rw [inf_comm (G.lo i),inf_assoc,inf_eq_right.mpr (G.le i)] at h
  rw [len_Icc,value]
  linarith only [h]

theorem grade : Grade 1 G.slice where
  nonneg := zero_le_one
  top := by
    apply WProd.ext
    intro i
    exact Subtype.ext (show G.lo i ⊔ (⊤ ⊓ G.hi i) = G.hi i by
      rw [top_inf_eq,sup_eq_right.mpr (G.le i)])
  mono _ _ h i := sup_le_sup_left (inf_le_inf h (le_refl (G.hi i))) (G.lo i)
  len_eq x := by
    simp only [WProd.len_eq,wt,part_len,← Finset.mul_sum,G.mass]
    ring

def Among (x : L) : Prop :=
  ∀ i, (x ≤ G.lo i ∨ G.lo i ≤ x) ∧ (x ≤ G.hi i ∨ G.hi i ≤ x)

theorem meet {x : L} (h : G.Among x) (y : L) :
    G.slice (x ⊓ y) = G.slice x ⊓ G.slice y := by
  apply WProd.ext
  intro i
  apply Subtype.ext
  change G.lo i ⊔ (x ⊓ y ⊓ G.hi i) = (G.lo i ⊔ (x ⊓ G.hi i)) ⊓ (G.lo i ⊔ (y ⊓ G.hi i))
  have he : x ⊓ y ⊓ G.hi i = (x ⊓ G.hi i) ⊓ (y ⊓ G.hi i) := by
    rw [inf_inf_inf_comm,inf_idem]
  rw [he]
  rcases (h i).1 with ha|ha
  · rw [sup_eq_left.mpr (inf_le_left.trans (inf_le_left.trans ha)),
      sup_eq_left.mpr (inf_le_left.trans ha),inf_eq_left.mpr le_sup_left]
  · have hb := le_inf ha (G.le i)
    rw [sup_eq_right.mpr hb,inf_comm (x ⊓ G.hi i) (G.lo i ⊔ _),
      sup_inf_assoc_of_le _ hb,inf_comm (y ⊓ G.hi i)]

theorem slice_dist (x y : L) : dist (G.slice x) (G.slice y) =
    (1/2 : ℝ) * ∑ i, dist (G.lo i ⊔ (x ⊓ G.hi i)) (G.lo i ⊔ (y ⊓ G.hi i)) := by
  rw [WProd.dist_eq,Finset.mul_sum]
  rfl

end Grading
end
end Tame
