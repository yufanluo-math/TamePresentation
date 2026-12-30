module
public import Harbater.CriticalGroup
public import FiniteSimple
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public noncomputable section
namespace Tame.Lifting
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

theorem sharp_rank [Finite G] (p : SimplePair.{u}) (s : Schreier.{u})
    {c : ℝ} (hc : 0 ≤ c) (hb : LogBound G c) : (Group.rank G : ℝ) ≤ 3 + c := by
  by_contra! hr
  have hp : 0 < Group.rank G := by
    exact_mod_cast (show 0 < (Group.rank G:ℝ) by linarith)
  let k := Group.rank G - 1
  have hk : c + 2 < (k:ℝ) := by
    unfold k
    rw [Nat.cast_sub hp,Nat.cast_one]
    linarith
  obtain ⟨J,_,_,f,hf,hj,e⟩ := critical (G := G) (m := k) (by unfold k; omega)
  have : Nontrivial J := not_subsingleton_iff_nontrivial.mp (fun hs =>
    hj.not_ge (Group.rank_eq_zero_iff.mpr hs |>.trans_le (Nat.zero_le k)))
  obtain ⟨N,hn,h⟩ := chief_exists (G := J)
  exact hj.not_ge (sharp_chief_bound p s hc (hb.quotient f hf) hk N h (e N hn h.1))


/-- The finite group lemma, for the literal number of crossed homomorphisms. -/
theorem cocycle_rank (J : Type) [Group J] [Finite J] {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ (A : Type) [Group A] [Finite A] [Nontrivial A] (ρ : J →* MulAut A),
      (Nat.card (Z1 ρ) : ℝ) ≤ (Nat.card A : ℝ) ^ a) :
    (Group.rank J : ℝ) ≤ a + 3 := by
  rw [add_comm]
  apply sharp_rank twoGenerators outerSoluble ha
  intro A _ _ ρ
  cases subsingleton_or_nontrivial A with
  | inl hs =>
    have : Nonempty (Z1 ρ) := ⟨⟨fun _ => 1,fun _ _ => by simp⟩⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩,
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩]
    simp
  | inr hn =>
    have : Nonempty (Z1 ρ) := ⟨⟨fun _ => 1,fun _ _ => by simp⟩⟩
    have p : (0:ℝ) < Nat.card (Z1 ρ) := Nat.cast_pos.mpr Nat.card_pos
    have q : (0:ℝ) < Nat.card A := Nat.cast_pos.mpr Nat.card_pos
    exact (Real.log_le_log p (h A ρ)).trans_eq (Real.log_rpow q a)

#check @cocycle_rank
#print axioms twoGenerators
#print axioms outerSoluble
#print axioms sharp_rank
#print axioms cocycle_rank

end Tame.Lifting
