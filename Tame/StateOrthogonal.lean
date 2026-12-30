module
public import Tame.Moving
public import Tame.FamilyLower

@[expose] public section

/-! The original price of the unmodified tuple is orthogonal to the unused register.
Both the fixed-point identity and the error estimate hold at every price scale. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology
namespace Tame
noncomputable section
open Polar Switch

theorem Polar.ch_subtract {X P : Type*} [Flags X] (m : Meter X) (p : Reg P)
    {x : X} (hx : m.Ch p.bits x) : m.Ch p.bits (subtract m p x) := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [subtract,Meter.eval,← act_neg m hz.gate,← act_add]
  apply Meter.Ch.act _ hz.gate
  rw [neg,← m.dial_add]
  apply m.ch_dial
  apply (Finset.coe_subset.mpr Finsupp.support_add).trans
  rw [Finset.coe_union]
  exact Set.union_subset hz.support (by simp)

namespace Table.Packet
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {V F : Type} [Fintype V] {w : V → ℝ}
  [FlagTheory.{1}] {u : Ops.Site w F} (T : TensorModel u) {N l : ℕ}
  (g : V → t.Γ) {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hp : Disjoint p.bits y.bits) (i j : t.I) (f : Mask t.H) (α : ℝ)

theorem ch_Q (u : Ops.Site w F) (r : Reg (s.U N l)) (c : t.Γ) :
    u.meter.Ch r.bits (Q u r c) :=
  ch_subtract _ _ (u.meter.ch_read (fresh_balanced c r.balanced) (depends r _))

theorem ch_Q₀ (u : Ops.Site w F) (p : Reg (s.P N l)) (c : t.Γ) :
    u.meter.Ch p.bits (Q₀ u p c) :=
  ch_subtract _ _ (u.meter.ch_read (old_balanced c p.balanced) (depends p _))

theorem minus_unit (hl : 0 < l) (y : Reg (Positions l)) :
    size (minusTest (u := u) y) = 1 := by
  have h := dist_cadd_left (u.meter.read y) (neg u.meter y.bits)
  rw [read_neg,dist_origin_left] at h
  rw [minusTest,size_dil (scale_nn l),← h,← size_dil (scale_nn l)]
  exact position_unit (u := u) hl y.balanced

theorem minus_zero (y : Reg (Positions l)) :
    len (minusTest (u := u) y) = 0 := by
  rw [minusTest,len_dil (scale_nn l),neg,u.meter.len_dial,mul_zero]

def tuple (u : Ops.Site w F) (g : V → t.Γ) (r : Reg (s.U N l)) (α : ℝ) (v : V) :=
  dil (α * scaleOf l) (Q u r (g v))

def oldTuple (u : Ops.Site w F) (g : V → t.Γ) (p : Reg (s.P N l)) (α : ℝ) (v : V) :=
  dil (α * scaleOf l) (Q₀ u p (g v))

theorem tuple_center :
    T.phi (tuple u g (p.prod y hp) α) = center T g hp α :=
  T.dilate (fun v => Q u (p.prod y hp) (g v)) _

theorem leaf_fixed (a : Fin N) (σ : t.J) (q : ℚ) :
    u.meter.act (move hp i j f a σ) (u.leaf (tuple u g (p.prod y hp) α) q) =
      u.leaf (tuple u g (p.prod y hp) α) q := by
  rw [Ops.Site.leaf,act_scale,← u.law.act]
  simp_rw [tuple,act_scale,move_Q]

include T hp in
theorem leaf_zero (q : ℚ) :
    pair (u.leaf (oldTuple u g p α) q) (minusTest (u := u) y) = 0 := by
  have h := T.price_on (x := fun v => dil (scale q) (oldTuple u g p α v))
    (fun v => ((ch_Q₀ u p (g v)).dil _).dil _)
  have hy : T.block.On y.bits (minusTest (u := u) y) := (T.ch_on (neg_ch u.meter y.bits)).dil _
  rw [Ops.Site.leaf,T.block.pair_eq (Finset.disjoint_coe.mpr hp) (h.dil _) hy,minus_zero,mul_zero]


include T hp in
theorem leaf_error [NeZero N] (ha : 0 ≤ α) (q : ℚ) :
    dist (u.leaf (tuple u g (p.prod y hp) α) q) (u.leaf (oldTuple u g p α) q) ≤
      α * scaleOf l * (2 * √(s.bStar N)) := by
  have hq := scale_pos q
  have hw : Weights w := ⟨fun v => (u.w_pos v).le,u.w_sum⟩
  let x := fun v => dil (scale q) (tuple u g (p.prod y hp) α v)
  let z := fun v => dil (scale q) (oldTuple u g p α v)
  have h (v : V) :
      dist (x v) (z v) ≤ scale q * (α * scaleOf l * (2 * √(s.bStar N))) := by
    have hα := mul_nonneg ha (scale_nn l)
    dsimp only [x,z,tuple,oldTuple]
    rw [dist_dil hq.le,dist_dil hα]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (replace_Q T hp (g v)) hα) hq.le
  rw [Ops.Site.leaf,Ops.Site.leaf,dist_dil (inv_nonneg.mpr hq.le),inv_mul_le_iff₀ hq]
  exact (u.law.lip x z).trans (hw.uniform h)

include T in
theorem leaf_pair [NeZero N] (hl : 0 < l) (ha : 0 ≤ α) (q : ℚ)
    (hsmall : α * scaleOf l * (2 * √(s.bStar N)) ≤ 1/1000) :
    -(1/1000) ≤ pair (u.leaf (tuple u g (p.prod y hp) α) q) (minusTest (u := u) y) := by
  have h := (abs_le.mp (abs_pair_sub_left (u.leaf (tuple u g (p.prod y hp) α) q)
    (u.leaf (oldTuple u g p α) q) (minusTest (u := u) y))).1
  rw [minus_unit hl,mul_one,leaf_zero T g hp α,sub_zero] at h
  exact le_trans (neg_le_neg ((leaf_error T g hp α ha q).trans hsmall)) h

omit [FlagTheory] in
theorem eventually_small (N : ℕ) (s : Packet t ξ) (α : ℝ) :
    ∀ᶠ l in atTop, α * scaleOf l * (2 * √(s.bStar N)) ≤ 1/1000 := by
  have h : Tendsto scaleOf atTop (𝓝 0) := (tendsto_sqrt_atTop.comp entropy_top).inv_tendsto_atTop
  exact ((h.const_mul α).mul_const _).eventually_le_const (by norm_num)

end Table.Packet
end
end Tame
