module
public import Tame.SharpCore

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Real
namespace Tame.Column
noncomputable section

open Filter Topology FixedPacking

theorem arbitrarily_fine {n m : ℕ} {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hr : log m < b * log n) (hn : 0 < n) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Tune, p.b = b ∧ (n : ℝ) ≤ p.P ∧ B ≤ p.P ∧ m ≤ Nat.card p.par.Γ ∧
      log m + 1/p.P ≤ p.P^2 ∧ exp (log m + 1/p.P) < (1 - margin p) * (n : ℝ) ^ p.b ∧
      2/p.P^4 < ε := by
  have : large.NeBot := by
    apply comap_neBot_iff.mpr
    intro s hs
    obtain ⟨k,hk⟩ := mem_atTop_sets.mp hs
    obtain ⟨l,hl⟩ := exists_nat_ge (exp 1e100)
    exact ⟨⟨max k l,hl.trans (by exact_mod_cast le_max_right k l)⟩,
      hk (max k l) (le_max_left ..)⟩
  have t : Tendsto (fun p : Param => 1/p.P) large (𝓝 0) :=
    tendsto_const_nhds.div_atTop Param.tendsto_P
  have u : Tendsto (fun p : Param => 2/p.P^4) large (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp Param.tendsto_P)
  have d : Tendsto (fun p : Param => p.P^2) large atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Param.tendsto_P
  have a : exp (log m + 0) < (1 - 0) * (n : ℝ)^b := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sub_zero, one_mul,add_zero, Real.rpow_def_of_pos hn',mul_comm (log n)]
    exact exp_lt_exp.mpr hr
  have r := Tendsto.eventually_lt (t.const_add (log m)).rexp
    ((tendsto_const_nhds.sub t).mul_const ((n:ℝ)^b)) a
  have g : ∀ᶠ p in large, m ≤ Nat.card p.Γ := by
    filter_upwards [Param.tendsto_r.eventually (eventually_ge_atTop m)] with p h
    rw [p.card_Γ, p.D_eq]
    exact h.trans ((Nat.le_self_pow (by decide) p.r).trans (Nat.le_self_pow (by decide) _))
  obtain ⟨p,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ :=
    ((t.eventually (ge_mem_nhds hb)).and ((t.eventually (ge_mem_nhds (sub_pos.mpr hb'))).and
      ((Param.tendsto_P.eventually (eventually_ge_atTop (n:ℝ))).and
      ((Param.tendsto_P.eventually (eventually_ge_atTop B)).and
      (g.and ((d.eventually (eventually_ge_atTop (log m + 1))).and
      ((t.eventually (ge_mem_nhds one_pos)).and (r.and (u.eventually (gt_mem_nhds he)))))))))).exists
  exact ⟨⟨p,b,h₁,h₂⟩,rfl,h₃,h₄,h₅,(add_le_add_right h₇ _).trans h₆,h₈,h₉⟩

end
end Tame.Column
