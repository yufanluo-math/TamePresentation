module
public import Tame.GaloisCriterion

@[expose] public section

/-! Direct application over K after transferring the count of cocycles.
The additive term in the generator bound is independent of the degree of K. -/
namespace Tame
open Module
universe u
variable (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K))
  {C : ℝ} (hc : 0 ≤ C) (h : CocycleEstimate.{u,u} C)
include hc h

theorem direct_tame_PS (ps : PaganoShusterman.{0,0}) :
    GeneratedBy (Gtame K S) ⌈3 + relativeCap K S C⌉₊ := by
  apply generated_of_relative K S hc h (tameField K S) (AlgHom.id _ _)
  intro L hl
  exact (Nat.cast_le (α := ℝ)).mp
    ((hl.rank_PS (relativeCap_nonneg K S hc) ps).trans (Nat.le_ceil _))

theorem direct_tame_simple (p : Lifting.SimplePair.{0}) (s : Lifting.Schreier.{0}) :
    GeneratedBy (Gtame K S) ⌈17 + relativeCap K S C⌉₊ := by
  apply generated_of_relative K S hc h (tameField K S) (AlgHom.id _ _)
  intro L hl
  exact (Nat.cast_le (α := ℝ)).mp
    ((hl.rank_small (relativeCap_nonneg K S hc) p s).trans (Nat.le_ceil _))

end Tame
