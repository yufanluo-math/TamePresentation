module
public import Tame.ContinuousCriterion

@[expose] public section

/-! Cocycle criterion for full Galois groups. The two alternatives use
only group-theoretic statements in universe zero. -/
namespace Tame
open Function Real Lifting
universe u

variable {J : Type u} [Group J] [Finite J] {c : ℝ}

theorem Lifting.LogBound.rank_small (h : LogBound J c) (hc : 0 ≤ c)
    (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0}) :
    (Group.rank J : ℝ) ≤ 17 + c := by
  obtain ⟨D,_,_,⟨e⟩⟩ := small_coefficient J
  have b : LogBound D c := by
    intro A _ _ ρ
    apply (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (Z1.card_le_inflate ρ e.toMonoidHom e.surjective))).trans
    exact h.any_coeff _
  rw [Group.rank_congr e]
  exact rank_of_simple p s hc b

theorem Lifting.LogBound.rank_PS (h : LogBound J c) (hc : 0 ≤ c)
    (ps : PaganoShusterman.{0,0}) : (Group.rank J : ℝ) ≤ 3 + c := by
  obtain ⟨D,_,_,⟨e⟩⟩ := small_coefficient J
  rw [Group.rank_congr e]
  apply rank_of_cocycles hc (ps D)
  intro A _ _ ρ
  apply (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Z1.card_le_inflate ρ e.toMonoidHom e.surjective))).trans
  exact h.any_coeff _

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem galois_criterion (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0}) :
    TopologicallyFG Gal(L/K) ↔ ∃ d : ℝ, 0 ≤ d ∧ ContinuousEstimate.{u,u} Gal(L/K) d := by
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d,Nat.cast_nonneg _,hd.continuous_estimate⟩
  · rintro ⟨d,hd,h⟩
    apply galois_fg_iff.mpr
    refine ⟨⌈17+d⌉₊, fun F => ?_⟩
    have hb : LogBound Gal(F/K) d := h.on_quotient
      (AlgEquiv.restrictNormalHom F.toIntermediateField)
      (InfiniteGalois.restrictNormalHom_continuous F.toIntermediateField)
      (AlgEquiv.restrictNormalHom_surjective L)
    exact (Nat.cast_le (α := ℝ)).mp ((hb.rank_small hd p s).trans (Nat.le_ceil _))

end Tame
