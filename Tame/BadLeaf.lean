module
public import Tame.WitnessRoot
public import Tame.Selected
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox

@[expose] public section

/-! Adapted from OpenAI Math, ShaFiniteness/Terminal/Interpolate.lean (Apache-2.0).
The fallback needs only approximate orthogonality. It yields zero cost for
each link separately, even with an arbitrary positive observation depth. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Terminal Real Filter
namespace Tame.Table
open Packet Aux
noncomputable section
variable [TapeTheory] {t : Table} {sp : Spectator} {i j : t.I}
  {f : Mask t.H} (hf : t.Binary i j f)
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  {M : Model (t.script sp)} {d P : ℝ} (hP : 0 < P)

theorem fallback (q : Nat.Primes) (hd : 0 < d) (S H : M.State)
    (he : -(1/1000) ≤ pair H S)
    (hinv : ∀ a σ, M.meter.act (move hp i j f a σ) H = H) :
    Witness (links hf hp hP M d) (Tame.digit M.toFS d q S)
      (Tame.digit M.toFS d q H) (√d/4) (-(d/100)) (d/10^100) := by
  let R := Tame.digit M.toFS d q
  have win : -(d/100) < pair (R H) (R S) := by
    refine lt_of_lt_of_le ?_ ((M.grade_readout q hd.le).le_pair_push
      (Y := F (M.V d).obj.Cut) H S)
    linarith only [mul_le_mul_of_nonneg_left he hd.le,hd]
  have ht := Levels.tendsto_round_approx (R H)
  obtain ⟨k,hk,hk'⟩ := (((ht.pair tendsto_const_nhds).eventually_const_lt win).and
    (Metric.tendsto_nhds.mp ht (√d/4) (by positivity))).exists
  let x := (Levels.approx k).round (R H)
  have supp : (Levels.approx k).Supports x := Levels.supports_round ..
  have me : SimpleOn {z | (M.V d).Good z} x := by
    refine ⟨supp.simple,supp.cases_cut (X := F (M.V d).obj.Cut)
      (P := fun a => (M.V d).Good a) (M.V d).good_top (M.V d).good_bot ?_⟩
    intro j'
    unfold x R Tame.digit
    rw [Levels.cut_round,M.cut_push_readout q hd.le]
    exact (M.neutral_readout q d _).good
  refine ⟨x,fun _ => x,me,fun _ => me,hk'.le,hk.le,?_⟩
  intro a b
  apply le_trans (b := 0) _ (by positivity)
  apply le_of_eq
  apply Link.Match.cost
  let p' := links hf hp hP M d a b
  refine supp.cases_cut (X := F (M.V d).obj.Cut) (P := fun z => p'.Free z z)
    p'.free_top p'.free_bot ?_
  intro j'
  unfold x
  rw [Levels.cut_round]
  exact ((binaryEvent sp hp a b hf).matched d hP M q hd.le (x := H) (y := H)
    (fun v _ => hinv a (t.embEquiv.symm v))) _

end
end Tame.Table
