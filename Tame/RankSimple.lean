module
public import Tame.ChiefBound
public import Tame.SectionOne

@[expose] public section

/-! Finite generation via two finite-simple-group facts. No crown theorem is needed. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

theorem rank_of_simple [Finite G] (p : SimplePair.{u}) (s : Schreier.{u})
    {c : ℝ} (hc : 0 ≤ c) (hb : LogBound G c) : (Group.rank G : ℝ) ≤ 17 + c := by
  by_contra! hr
  have hp : 0 < Group.rank G := by
    exact_mod_cast (show 0 < (Group.rank G:ℝ) by linarith)
  let k := Group.rank G - 1
  have hk : c + 16 ≤ (k:ℝ) := by
    unfold k
    rw [Nat.cast_sub hp,Nat.cast_one]
    linarith
  obtain ⟨J,_,_,f,hf,hj,e⟩ := critical (G := G) (m := k) (by unfold k; omega)
  have : Nontrivial J := not_subsingleton_iff_nontrivial.mp (fun hs =>
    hj.not_ge (Group.rank_eq_zero_iff.mpr hs |>.trans_le (Nat.zero_le k)))
  obtain ⟨N,hn,h⟩ := chief_exists (G := J)
  exact hj.not_ge (chief_bound p s hc (hb.quotient f hf) hk N h (e N hn h.1))

end Tame.Lifting

namespace Tame
universe v

theorem rank_via_simple {C : ℝ} (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0})
    (hc : 0 ≤ C) (h : CocycleEstimate.{0,0} C) : RankEstimate.{v} (C + 14) := by
  apply rank_estimate_universe
  intro L _ _ _
  have h₁ := Lifting.rank_of_simple (G := Gal(L/ℚ)) p s
    (mul_nonneg hc (add_nonneg zero_le_one (rootLog_nonneg L))) (h L)
  linarith [rootLog_nonneg L]

theorem tame_via_simple {C : ℝ} (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0})
    (hc : 0 ≤ C) (h : CocycleEstimate.{0,0} C) (K : Type v) [Field K] [NumberField K]
    (S : Finset (PrimePlace K)) : TopologicallyFG (Gtame K S) :=
  tame_of_rank_estimate K S (add_nonneg hc (by norm_num)) (rank_via_simple p s hc h)

end Tame

