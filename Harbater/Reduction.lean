module
public import Harbater.RankThree
public import Harbater.Support

/-! A precise entropy target and the consequences for Krull groups. -/
@[expose] public section
noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def LabelBound (B : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (S : Support) (E : Level), Admissible ℚ S E →
    ∀ (A C : Type) [Group A] [Finite A] [Nontrivial A] [Finite C] [Nonempty C],
    Labels E.G A C (Points E (marks n S)) →
    log (Nat.card C) ≤ (B * exp (2*(n:ℝ)) + ∑ p ∈ marks n S, 24 * charge n p) *
      log (Nat.card A)

variable {B : ℝ} (hb : 0 ≤ B) (hl : LabelBound B)
include hl in
lemma level_count_nat (S : Support) (E : Level) (h : Admissible ℚ S E) {n : ℝ} (hn : 1 ≤ n) (int : ∃ m : ℕ, n = m) :
    Lifting.LogBound E.G (194/n * size S + (B+774) * exp (2*n)) := by
  intro A _ _ ρ
  have hn' : 0 < n := by linarith
  let T := marks n S
  let b := B * exp (2*n) + ∑ p ∈ T, 24 * charge n p
  have he : (2:ℝ) * Nat.card (Option T) + b ≤
      194/n * size S + (B+774) * exp (2*n) := by
    have hc : Nat.card (Option T) = T.card + 1 := by simp [Nat.card_eq_fintype_card]
    have q : ∑ p ∈ T, (2 + 24 * charge n p) ≤
        (194/n) * size S + 386 * (exp n + 1) := sum_charges S hn'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at q
    rw [hc,Nat.cast_add,Nat.cast_one]
    unfold b
    have h₁ := exp_le_exp.mpr (show n ≤ 2*n by linarith)
    have h₂ := one_le_exp_iff.mpr (show 0 ≤ 2*n by linarith)
    linarith only [q,h₁,h₂]
  have he' : ((↑(∑ _p : Option T, (2:ℕ)) : ℝ) + b) ≤
      194/n * size S + (B+774) * exp (2*n) := by
    simpa [Nat.card_eq_fintype_card,mul_comm] using he
  refine le_trans ((tamePoints E T h).counting ρ (b := b) ?_)
    (mul_le_mul_of_nonneg_right he' (log_natCast_nonneg _))
  intro C _ _ z
  cases subsingleton_or_nontrivial A with
  | inl hs =>
    have : Subsingleton C := z.separate.subsingleton
    simp
  | inr ht =>
    obtain ⟨m,rfl⟩ := int
    exact hl m (by exact_mod_cast hn') S E h A C z

include hl hb in
lemma level_count (S : Support) (E : Level) (h : Admissible ℚ S E) {n : ℝ} (hn : 1 ≤ n) :
    Lifting.LogBound E.G (194/n * size S + (B+774) * exp 2 * exp (2*n)) := by
  intro A _ _ ρ
  have hp : 0 < n := by linarith
  have hceil := Nat.le_ceil n
  have he : (⌈n⌉₊:ℝ) < n+1 := Nat.ceil_lt_add_one hp.le
  have hS := size_nonneg S
  refine (level_count_nat hl S E h (hn.trans hceil) ⟨_,rfl⟩ A ρ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hp hceil) hS
  · rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

def costConstant (B : ℝ) := (B + 774) * exp 2 + 3 + 194 * log 3

lemma costConstant_nonneg (h : 0 ≤ B) : 0 ≤ costConstant B := by
  unfold costConstant
  have : 0 ≤ log 3 := log_nonneg (by norm_num)
  positivity

include hl hb in
theorem cost_layer (S : Support) (L : FiniteLayer ℚ) (h : GoodLayer ℚ S L)
    (n : ℝ) (hn : 1 ≤ n) :
    (Group.rank Gal(L/ℚ) : ℝ) ≤ (194/n) * size S + costConstant B * exp (2*n) := by
  obtain ⟨E,he,⟨e⟩⟩ := extend L h
  have hp : 0 < n := by linarith
  have hi := size_nonneg (insert (rational third) S)
  have g := Lifting.sharp_rank twoGenerators outerSoluble (by positivity)
    (level_count hb hl _ E he hn)
  have ge : (Group.rank Gal(L/ℚ) : ℝ) ≤ (Group.rank E.G : ℝ) :=
    Nat.cast_le.mpr (rank_le_of_embedding e)
  have ha := mul_le_mul_of_nonneg_left (size_insert S) (by positivity : 0 ≤ (194:ℝ)/n)
  have h3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  have hm : 194/n * log 3 ≤ 194 * log 3 :=
    mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hn) h3
  have hh : 1 ≤ exp (2*n) := one_le_exp_iff.mpr (by linarith)
  have ht := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 3+194*log 3 by positivity)
  unfold costConstant
  linarith only [ge,g,ha,hm,ht]

lemma from_layers (S : Support) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ L : FiniteLayer ℚ, GoodLayer ℚ S L → (Group.rank Gal(L/ℚ) : ℝ) ≤ d) :
    TestGeneration S d := by
  have H : GeneratedBy (Gtame ℚ S) ⌊d⌋₊ := by
    apply (tame_iff_composites ℚ S _).mpr
    intro s
    exact Nat.le_floor (h _ (composite_good ℚ S s))
  have hh {k : ℕ} (h : k ≤ ⌊d⌋₊) : (k:ℝ) ≤ d :=
    (Nat.cast_le.mpr h).trans (Nat.floor_le hd)
  obtain ⟨F,hf,hdense⟩ := H.dense_finset
  exact ⟨⟨F,hh hf,hdense⟩, fun _ _ _ _ _ f hc hs => hh (H.rank_le f hc hs)⟩

include hb hl in
theorem from_labels (S : Support) :
    TestGeneration S ((4*194 + 8*exp 2*costConstant B) * target (size S)) := by
  have hs := size_nonneg S
  have hc := costConstant_nonneg hb
  refine from_layers S _ (mul_nonneg (by positivity)
    (le_trans zero_le_one (target_ge hs))) ?_
  exact fun L h => optimize (by norm_num) hc hs (cost_layer hb hl S L h)

include hb hl in
theorem epsilon_from_labels {ε : ℝ} (he : 0 < ε) (S : Support) :
    TestGeneration S (ε * size S + costConstant B * exp (2*(1+194/ε))) := by
  have hs := size_nonneg S
  have hc := costConstant_nonneg hb
  refine from_layers S _ (by positivity) ?_
  exact fun L h => epsilon (by norm_num) hs he (cost_layer hb hl S L h)

#print axioms cost_layer
#print axioms from_labels
#print axioms epsilon_from_labels
end Harbater
