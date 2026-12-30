module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith

/- Order-theoretic localization at the support of a twofold difference.
   An element dies after adding two increments if its two images vanish.
   We only require this implication when the increments are disjoint. -/
@[expose] public section

namespace Harbater
set_option autoImplicit false

abbrev Pins (W : Type*) := W → ℝ
def Apart {W : Type*} (p q : Pins W) : Prop := ∀ w, p w = 0 ∨ q w = 0

structure Obstruction (W : Type*) where
  dies : Pins W → Pins W → Prop
  left : ∀ a b p q, 0 ≤ a → 0 ≤ b → 0 ≤ p → 0 ≤ q → Apart p q →
      dies (a+p) b → dies (a+q) b → dies a b
  right : ∀ a b p q, 0 ≤ a → 0 ≤ b → 0 ≤ p → 0 ≤ q → Apart p q →
      dies a (b+p) → dies a (b+q) → dies a b

namespace Obstruction
variable {W I : Type*} (K : Obstruction W)

lemma minimum (p q b : Pins W) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (h : K.dies p b) (h' : K.dies q b) :
    K.dies (p ⊓ q) b := by
  let c := p ⊓ q
  have ho : Apart (p-c) (q-c) := by
    intro w
    rcases le_total (p w) (q w) with ha|ha
    · exact Or.inl (by simp [c,inf_eq_left.mpr ha])
    · exact Or.inr (by simp [c,inf_eq_right.mpr ha])
  refine K.left c b (p-c) (q-c) (le_inf hp hq) hb
    (fun w => sub_nonneg.mpr (inf_le_left : p w ⊓ q w ≤ p w))
    (fun w => sub_nonneg.mpr (inf_le_right : p w ⊓ q w ≤ q w)) ho ?_ ?_
  · rw [show c + (p - c) = p by funext w; simp only [Pi.add_apply,Pi.sub_apply]; linarith]; exact h
  · rw [show c + (q - c) = q by funext w; simp only [Pi.add_apply,Pi.sub_apply]; linarith]; exact h'

/-- An auxiliary direction supported off a guard can be deleted. -/
lemma remove (G H a p q : Pins W) (hg : 0 ≤ G) (hh : 0 ≤ H) (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpg : Apart p G) (hqh : Apart q H)
    (guardL : ∀ b, 0 ≤ b → K.dies (a+G) b)
    (guardR : K.dies (a+p) H)
    (h : K.dies (a+p) q) :
    K.dies a 0 := by
  refine K.left a 0 p G ha le_rfl hp hg hpg ?_ (guardL 0 le_rfl)
  exact K.right (a+p) 0 q H (fun w => add_nonneg (ha w) (hp w)) le_rfl hq hh hqh
    (by simpa using h) (by simpa using guardR)

/-- A finite nonempty collection of annihilating increases with no
common support kills before any increase. -/
lemma finiteMinimum (s : Finset I) (v : I → Pins W)
    (hn : s.Nonempty) (hv : ∀ i ∈ s, 0 ≤ v i)
    (hk : ∀ i ∈ s, K.dies (v i) 0) :
    ∃ c : Pins W, 0 ≤ c ∧ K.dies c 0 ∧ ∀ i ∈ s, c ≤ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hn
  | @insert i s hi ih =>
    have hvi := hv i (Finset.mem_insert_self _ _)
    have hki := hk i (Finset.mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with he | hs
    · subst s
      exact ⟨v i,hvi,hki,by simp⟩
    have sub : s ⊆ insert i s := Finset.subset_insert _ _
    obtain ⟨c,hc,kc,le⟩ := ih hs (fun j hj => hv j (sub hj)) (fun j hj => hk j (sub hj))
    refine ⟨v i ⊓ c,le_inf hvi hc,K.minimum _ _ _ hvi hc le_rfl hki kc,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact inf_le_left
    · exact inf_le_right.trans (le j h)

theorem localize [Fintype I] [Nonempty I] (G H : Pins W) (v p q : I → Pins W)
    (hg : 0 ≤ G) (hh : 0 ≤ H)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpg : ∀ i, Apart (p i) G) (hqh : ∀ i, Apart (q i) H)
    (hcover : ∀ w, ∃ i, v i w = 0)
    (guardL : ∀ a b, 0 ≤ a → 0 ≤ b → K.dies (a+G) b)
    (guardR : ∀ a, 0 ≤ a → K.dies a H)
    (hw : ∀ i, K.dies (v i + p i) (q i)) :
    K.dies 0 0 := by
  have root (i : I) : K.dies (v i) 0 :=
    K.remove G H _ _ _ hg hh (hv i) (hp i) (hq i) (hpg i) (hqh i)
      (fun b hb => guardL _ b (hv i) hb)
      (guardR _ (fun w => add_nonneg (hv i w) (hp i w))) (hw i)
  obtain ⟨c,hc,kc,le⟩ := K.finiteMinimum Finset.univ v Finset.univ_nonempty
    (fun i _ => hv i) (fun i _ => root i)
  have hz : c = 0 := by
    apply le_antisymm _ hc
    intro w
    obtain ⟨i,hi⟩ := hcover w
    exact (le i (Finset.mem_univ i) w).trans hi.le
  rwa [hz] at kc
end Obstruction

#print axioms Obstruction.minimum
#print axioms Obstruction.remove
#print axioms Obstruction.localize
end Harbater
