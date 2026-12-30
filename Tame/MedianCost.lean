module
public import Tame.CutComparison
public import Tame.RealDose

@[expose] public section

/-! The indicators used in the proof are paid for directly, by
independence of registers before insertion of the fresh coordinate. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Table.Packet
open Tame.Polar Tame.Switch
noncomputable section
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {V B : Type} [Fintype V] {w : V → ℝ} {u : Ops.Site w B}
  (T : TensorModel u) (g : V → t.Γ)
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  {α : ℝ} (ha : 0 ≤ α) (ρ : ℚ)

theorem median_size (y : Reg (Positions l)) :
    size (indic (median u y)) ≤ 1 := by
  apply (sq_le_sq₀ (size_nonneg _) zero_le_one).mp
  rw [indic,size_sq_ind,one_pow]
  exact (len_le_total _).trans_eq ((rate_F _).symm.trans u.normalized)

include T hp ha in
theorem old_median_pair :
    let X := fun v => dil (scale ρ) (oldTuple u g p α v)
    (∀ v, pair (X v) (indic (median u y)) = 0) ∧
    pair (u.price X) (indic (median u y)) = 0 := by
  intro X
  have h (v : V) : u.meter.Ch p.bits (X v) := ((ch_Q₀ u p (g v)).dil _).dil _
  have hl (v : V) : len (X v) = 0 := by
    dsimp only [X,oldTuple,Q₀,subtract,neg]
    rw [len_dil (scale_pos ρ).le,len_dil (mul_nonneg ha (scale_nn l)),
      len_cadd,u.meter.len_read,u.meter.len_dial,add_zero,mul_zero,mul_zero]
  have hm : T.block.On y.bits (minusTest (u := u) y) := (T.ch_on (neg_ch u.meter y.bits)).dil _
  have hy : T.block.On y.bits (indic (median u y)) := T.block.on_indic.mpr (hm 0)
  constructor
  · intro v
    rw [T.block.pair_eq (Finset.disjoint_coe.mpr hp) (T.ch_on (h v)) hy,hl,zero_mul]
  · rw [T.block.pair_eq (Finset.disjoint_coe.mpr hp) (T.price_on h) hy,u.law.trace]
    simp [hl]

include T hp ha in
theorem median_cost [NeZero N] (Y : V → u.X) (b : ℝ)
    (he : Close u ρ Y (tuple u g (p.prod y hp) α) b)
    (hsmall : α * scaleOf l * (2 * √(s.bStar N)) ≤ 1/1000) :
    let A := median u y
    (∀ v, |pair (Y v) (indic A) + b * len A| ≤ scale ρ) ∧
    |pair (u.price Y) (indic A) + b * len A| ≤ scale ρ := by
  intro A
  let X := fun v => dil (scale ρ) (oldTuple u g p α v)
  have hs := scale_pos ρ
  have hα := mul_nonneg ha (scale_nn l)
  have hd (v : V) : dist (shift (Y v) b) (X v) ≤ scale ρ := by
    refine (dist_triangle _ (dil (scale ρ) (tuple u g (p.prod y hp) α v)) _).trans ?_
    apply (add_le_add (he v) le_rfl).trans
    dsimp only [X,tuple,oldTuple]
    rw [dist_dil hs.le,dist_dil hα]
    linarith only [hs,mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (replace_Q T hp (g v)) hα).trans hsmall) hs.le]
  have bound (x z : u.X) (hz : pair z (indic A) = 0) (hd : dist (shift x b) z ≤ scale ρ) :
      |pair x (indic A) + b * len A| ≤ scale ρ := by
    have h := (abs_pair_sub_left (shift x b) z (indic A)).trans
      (mul_le_mul hd (median_size y) (size_nonneg _) hs.le)
    rw [pair_shift_left,hz,sub_zero,mul_one,indic,len_ind] at h
    exact h
  obtain ⟨hv,hp'⟩ := old_median_pair T g hp ha ρ
  refine ⟨fun v => bound _ _ (hv v) (hd v),bound _ _ hp' ?_⟩
  have hw : Weights w := ⟨fun v => (u.w_pos v).le,u.w_sum⟩
  have e := (u.law.lip (fun v => shift (Y v) b) X).trans (hw.uniform hd)
  rwa [u.law.cash,← Finset.sum_mul,u.w_sum,one_mul] at e

end
end Tame.Table.Packet
