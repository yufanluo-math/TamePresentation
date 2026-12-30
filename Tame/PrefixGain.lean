module
public import Tame.PrefixShift
public import Tame.TensorRead

@[expose] public section

/-! Pairing gain from preservation of a weighted reading. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv Real
namespace Tame.Switch
noncomputable section
variable {P D S Y K R A : Type*} {V F : Type} [Fintype V] {w : V → ℝ}
  [FlagTheory.{1}] {u : Ops.Site w F} (T : TensorModel u)

theorem gain_pair {p : Reg P} {z : Reg (S × Y)} (h : Disjoint p.bits z.bits)
    {C : u.X} (hC : T.block.On p.bits C) (s : P → S) (hs : Balanced (fun i => s (p i)))
    {t : ℝ} (ht : 0 ≤ t)
    (hk : 2 * pair (cadd C (dil t (u.meter.read z))) (u.meter.read (fun i => (z i).1)) ≤
      pair (cadd C (dil t (u.meter.read z)))
        (cadd (u.meter.read (fun i => s (p i))) (u.meter.read (fun i => (z i).1)))) :
    t * log (Nat.card S) ≤ pair C (u.meter.read (fun i => s (p i))) := by
  have hd := Finset.disjoint_coe.mpr h
  have hZ := T.ch_on (u.meter.ch_read z.balanced z.dep)
  have hA := T.ch_on (u.meter.ch_read z.balanced.fst (depends z Prod.fst))
  have hS := T.ch_on (u.meter.ch_read hs (depends p _))
  have hR := T.block.rotates hd.symm hA (hZ.dil t) hC
  have hzero := T.block.pair_eq hd.symm hA hC
  rw [Meter.len_read, zero_mul] at hzero
  have hp : pair (dil t (u.meter.read z)) (u.meter.read (fun i => (z i).1)) =
      t * log (Nat.card S) := by
    rw [pair_dil_left ht, u.meter.pair_read z.balanced z.balanced.fst
      (fun _ _ e => congrArg Prod.fst e), u.normalized, one_mul]
  have he := T.block.pair_add hd hS hA hC (hZ.dil t) (u.meter.len_read _) (u.meter.len_read _)
  rw [hR.cycle.swap, pair_comm C, hzero, hp,
    pair_comm (cadd C _), he, pair_comm _ C, pair_comm _ (dil t _), hp] at hk
  linarith

variable {p : Reg P} {z : Reg (S × Y)} {x : V → P → A}

theorem prefix_gain [Finite P] [Fintype S] [Fintype Y] [DecidableEq S] [DecidableEq Y]
    [AddGroup S] [Nontrivial (Perm (S × Y))]
    (h : Disjoint p.bits z.bits) (hx : ∀ v, Balanced (fun i => x v (p i)))
    (hn : 5 ≤ Nat.card (S × Y)) (he : Even (Nat.card Y))
    (d : P → D) (r : P → R) (k : P → K) (s : P → S)
    (hd : Balanced (fun i => d (p i))) (hs : Balanced (fun i => s (p i)))
    (hk : ∀ v i j, x v i = x v j → k i = k j)
    (hdet : ∀ i j, d i = d j → r i = r j → k i = k j → s i = s j)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (perm : R ↪ Perm (S × Y))
    (hperm : u.meter.act (turn (p.prod z h) (perm ∘ r))
        (cadd (mean T p x) (dil t (u.meter.read z))) = cadd (mean T p x) (dil t (u.meter.read z))) :
    t * log (Nat.card S) ≤ pair (cadd (u.meter.read (fun i => d (p i))) (mean T p x))
      (u.meter.read (fun i => s (p i))) := by
  have hu := T.ch_on (u.meter.ch_read hd (depends p d))
  have hb := mean_on T hx
  have hz := T.ch_on (u.meter.ch_read z.balanced z.dep)
  have ha := T.block.rotates (Finset.disjoint_coe.mpr h) hu hb (hz.dil t)
  refine gain_pair T h (hu.cadd hb) _ hs ht ?_
  apply add_control u.meter (p.prod z h) _ hn he d r k s _ _ perm _ hdet
    (z.balanced.fst.prod hs (depends z Prod.fst) (depends p s) (Finset.disjoint_coe.mpr h).symm)
  · intro f
    rw [cadd_comm (u.meter.read _) (mean ..),ha.swap.assoc,act_add,
      mean_fixed T hx h]
    exact congrArg (cadd (mean T p x)) (fixes_segment_read u.meter (p.prod z h) d (f ∘ d)
        (fun _ _ e => congrArg f e)
        (hd.prod z.balanced (depends p d) z.dep (Finset.disjoint_coe.mpr h)) ht ht')
  · intro f
    rw [ha.assoc,act_add, mean_segment T hx h ht ht' (f ∘ k) (fun v i j e => congrArg f (hk v i j e))]
    exact congrArg (fun y => cadd y (cadd (mean T p x) (dil t (u.meter.read z))))
      (fixes_base _ (p.prod z h) d (f ∘ k) hd)
  · rw [ha.assoc,act_add,hperm]
    exact congrArg (fun y => cadd y (cadd (mean T p x) (dil t (u.meter.read z))))
      (fixes_base _ (p.prod z h) d (perm ∘ r) hd)

theorem prefix_finite {a : TapeBits → D} {s : TapeBits → S}
    (has : Balanced (fun i => (a i,s i))) {t h : ℝ} (hh : 0 < h) (B : u.X)
    (hb : t * log (Nat.card S) ≤ pair (cadd (u.meter.read a) B) (u.meter.read s)) :
    t * log (Nat.card S) - log (Nat.card S) / (2*h) ≤
      increment B (u.meter.read a) (u.meter.read s) h := by
  have h1 := direction_finite B _ _ (u.meter.pair_read_zero (r := a) (s := s) has)
    (zero_le_one' ℝ) hh
  rw [dil_one_eq,one_mul,u.meter.size_read_sq (r := s) has.snd,u.normalized,one_mul] at h1
  exact le_trans (sub_le_sub hb le_rfl) h1

end
end Tame.Switch
