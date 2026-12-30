module
public import Tame.GoodReport
public import Tame.LeafAssembly

@[expose] public section

/-! Signal survives the change of tuple and the rescaling of a leaf.
The replacement on the original register is orthogonal for each entry. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Table.Packet
open Tame.Polar
noncomputable section
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {V F : Type} [Fintype V] {w : V → ℝ}
  {u : Ops.Site w F} (T : TensorModel u) {N l : ℕ}
  (g : V → t.Γ) {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hp : Disjoint p.bits y.bits) (α : ℝ)

include T hp in
theorem old_entry_pair (v : V) :
    pair (oldTuple u g p α v) (minusTest (u := u) y) = 0 := by
  have hx : T.block.On p.bits (oldTuple u g p α v) :=
    (T.ch_on (ch_Q₀ u p (g v))).dil _
  have hy : T.block.On y.bits (minusTest (u := u) y) := (T.ch_on (neg_ch u.meter y.bits)).dil _
  rw [T.block.pair_eq (Finset.disjoint_coe.mpr hp) hx hy,minus_zero,mul_zero]

include T in
theorem entry_pair [NeZero N] (hl : 0 < l) (ha : 0 ≤ α) (v : V)
    (hsmall : α * scaleOf l * (2 * √(s.bStar N)) ≤ 1/1000) :
    -(1/1000) ≤ pair (tuple u g (p.prod y hp) α v) (minusTest (u := u) y) := by
  have h := (abs_le.mp (abs_pair_sub_left (tuple u g (p.prod y hp) α v)
    (oldTuple u g p α v) (minusTest (u := u) y))).1
  rw [minus_unit hl,mul_one,old_entry_pair T g hp α,sub_zero,tuple,oldTuple,
    dist_dil (mul_nonneg ha (scale_nn l))] at h
  exact le_trans (neg_le_neg ((mul_le_mul_of_nonneg_left
    (replace_Q T hp (g v)) (mul_nonneg ha (scale_nn l))).trans hsmall)) h

variable (u) (ρ : ℚ) (X Z : V → u.X) (b : ℝ)

def Close : Prop := ∀ v, dist (shift (X v) b) (dil (scale ρ) (Z v)) ≤ scale ρ / 1000

theorem Close.price (h : Close u ρ X Z b) :
    dist (shift (u.price X) b) (dil (scale ρ) (u.leaf Z ρ)) ≤ scale ρ / 1000 := by
  have hw : Weights w := ⟨fun v => (u.w_pos v).le,u.w_sum⟩
  rw [Ops.Site.leaf,dil_inv_dil (scale_pos _)]
  have e := (u.law.lip (fun v => shift (X v) b) (fun v => dil (scale ρ) (Z v))).trans
    (hw.uniform h)
  rwa [u.law.cash,← Finset.sum_mul,u.w_sum,one_mul] at e

theorem Close.sum (h : Close u ρ X Z b) (Y : u.X) (hz : len Y = 0) (hy : size Y = 1)
    (hp : ∀ v, -(1/1000) ≤ pair (Z v) Y) :
    -(scale ρ / 500) ≤ ∑ v, w v * pair (X v) Y := by
  calc
    _ = ∑ v, w v * (-(scale ρ / 500)) := by rw [← Finset.sum_mul,u.w_sum,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (u.w_pos v).le
      have e := (abs_le.mp (abs_pair_sub_left (shift (X v) b) (dil (scale ρ) (Z v)) Y)).1
      rw [hy,mul_one,pair_shift_left,hz,mul_zero,add_zero,pair_dil_left (scale_pos _).le] at e
      linarith only [e,h v,mul_le_mul_of_nonneg_left (hp v) (scale_pos ρ).le]

end
end Tame.Table.Packet
