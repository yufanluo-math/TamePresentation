module
public import Tame.SharpData
public import Tame.SharpTime

@[expose] public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv Real
namespace Tame.Column.Readings
noncomputable section

open Filter Topology
variable {V F I : Type} [Fintype V] {w : V → ℝ} [FlagTheory.{1}]
  {s : Ops.Site w F} {T : TensorModel s} {m : ℕ} [Fintype I] [Nonempty I]
  (R : Readings T m I)

def point (b : ℝ) (i : I) := cadd (dil b (R.ray none)) (dil (1-b) (R.ray (some i)))

omit [Fintype I] [Nonempty I] in
theorem continuous_point (i : I) : Continuous (fun b => R.point b i) :=
  (continuous_id.dil continuous_const).cadd ((continuous_const.sub continuous_id).dil continuous_const)

theorem approximate [NeZero m] {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (h : log m < b * log (Nat.card I)) {ε : ℝ} (he : 0 < ε) :
    ∃ i j, i ≠ j ∧ dist (R.point b i) (R.point b j) < ε := by
  obtain ⟨B,hB⟩ := R.variance
  obtain ⟨p,eq,hn,hbnd,hg,ho,hr,hε⟩ := arbitrarily_fine hb hb' h Nat.card_pos B he
  have g (v c) : ∃ W : NNReal, (W : ℝ) ≤ p.par.P ∧
      displ 0 (R.x v c) = ProbabilityTheory.gaussianReal 0 W := by
    obtain ⟨W,hW,hw⟩ := hB v c
    exact ⟨W,hW.trans hbnd,hw⟩
  obtain ⟨D,k,hk,e⟩ := R.build p.par hg g
  obtain ⟨i,j,hij,hh⟩ := Edge.Stars.finite_collision (p := p) D k hk hn ho hr
  have eh (i) : FixedPacking.mix p (D.ray none) (D.ray (some i)) = R.point b i := by
    rw [FixedPacking.mix, FixedPacking.ρ, FixedPacking.θ, eq, e, e, point, cadd_comm]
  rw [eh, eh] at hh
  exact ⟨i,j,hij,hh.trans_lt hε⟩

theorem inside [NeZero m] {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (h : log m < b * log (Nat.card I)) :
    ∃ i j, i ≠ j ∧ R.point b i = R.point b j := by
  by_contra! H
  have k : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → ε < dist (R.point b i) (R.point b j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hne => False.elim (hne hij))
    · exact ((eventually_lt_nhds (dist_pos.mpr (H i j hij))).filter_mono nhdsWithin_le_nhds).mono
        (fun _ h _ => h)
  obtain ⟨ε,hε,hk⟩ := (eventually_mem_nhdsWithin.and k).exists
  obtain ⟨i,j,hij,d⟩ := R.approximate hb hb' h (show 0 < ε from hε)
  exact (hk i j hij).not_ge d.le

theorem boundary (hm : 1 < m) (hn : m < Nat.card I) :
    let b := log m / log (Nat.card I)
    ∃ i j, i ≠ j ∧ R.point b i = R.point b j := by
  let b := log m / log (Nat.card I)
  have : NeZero m := ⟨by omega⟩
  have ma : 1 < (m:ℝ) := by exact_mod_cast hm
  have mn : (m:ℝ) < Nat.card I := by exact_mod_cast hn
  have d := log_pos (ma.trans mn)
  have b₁ : 0 < b := div_pos (log_pos ma) d
  have b₂ : b < 1 := (div_lt_one d).mpr (log_lt_log (by linarith) mn)
  change ∃ i j, i ≠ j ∧ R.point b i = R.point b j
  by_contra! H
  have k : ∀ᶠ t in 𝓝[>] b, ∀ i j, i ≠ j → R.point t i ≠ R.point t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hne => False.elim (hne hij))
    · have l := ((R.continuous_point i).dist (R.continuous_point j)).tendsto b
      have a := l.eventually (lt_mem_nhds (dist_pos.mpr (H i j hij)))
      exact (a.filter_mono nhdsWithin_le_nhds).mono (fun _ h _ => dist_pos.mp h)
  obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := (Eventually.and (Ioo_mem_nhdsGT b₂) k).exists
  obtain ⟨i,j,hij,e⟩ := R.inside (b₁.trans h₁) h₂ ((div_lt_iff₀ d).mp h₁)
  exact ht i j hij e

end
end Tame.Column.Readings
