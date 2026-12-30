module
public import Tame.Coarse
public import Tame.StateOrthogonal

@[expose] public section

/-! The two independent coordinate systems give the two cancellations.
The estimate on the sum of pairings eliminates the full alphabet size. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame
open Polar Switch
noncomputable section
variable {X P : Type*} [Flags X] (m : Meter X)

theorem Polar.subtract_add (r : Reg P) {x a : X}
    (hx : m.Ch r.bits x) (ha : m.Ch r.bits a) :
    cadd (subtract m r x) a = subtract m r (cadd x a) := by
  have h : Rotates x a (neg m r.bits) := by
    have h1 := pair_super (cadd x a) (m.read r) (neg m r.bits)
    rw [read_neg,pair_zero_right] at h1
    have h2 := pair_cadd x a (m.read r)
    apply le_antisymm _ (pair_cadd ..)
    rw [complement_pair m r hx,complement_pair m r ha]
    linarith only [h1,h2]
  rw [subtract,subtract,h.cycle.cycle.swap.assoc,cadd_comm (neg ..),← h.assoc]

theorem beta_pair {q v a : X} (ho : cadd q a = 0) {e b : ℝ}
    (he : 0 ≤ e) (hb : 0 ≤ b) (hs : size (cadd v a) ^ 2 = e)
    (hd : dist q v ≤ √b + √(e+b)) :
    -(b + √(b*(e+b))) ≤ pair v q + pair v a := by
  have h0 := dist_cadd_left q a
  rw [ho,dist_origin_left] at h0
  have h := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_comm,dist_sq_eq,add_sq,sq_sqrt hb,sq_sqrt (add_nonneg he hb)] at h
  rw [size_sq_cadd,← h0] at hs
  rw [sqrt_mul hb]
  linarith only [h,hs]

namespace Table.Packet
open Tame.Array Tame.Dyadic
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {V F : Type} [Fintype V] {w : V → ℝ}
  {u : Ops.Site w F} (T : TensorModel u)
  {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hp : Disjoint p.bits y.bits) (g : t.Γ)

def visible (u : Ops.Site w F) (r : Reg (s.U N l)) (g : t.Γ) :=
  subtract u.meter r (u.meter.read (fun i => s.old g (r i).1))

def side (u : Ops.Site w F) (p : Reg (s.P N l)) (g : t.Γ) :=
  u.meter.read (fun i => s.aux g 1 (p i))

theorem fresh_side (r : Reg (s.U N l)) :
    cadd (Q u r g) (u.meter.read (fun i => s.aux g 1 (r i).1)) = 0 := by
  have hb := fresh_pair (entryPartition g).one_mem r.balanced
  have he : (fun z => (s.coords g 1 z).1) = s.readOut g :=
    funext (s.coords_fst (entryPartition g).one_mem)
  have h := u.meter.read_equiv r.balanced (fullCoords (s.coords g 1))
  change u.meter.read (fun i => (after (fun z => (s.coords g 1 z).1) (r i),
    s.aux g 1 (r i).1)) = _ at h
  rw [he] at h
  rw [Q,subtract_add _ r (u.meter.ch_read hb.fst (depends r (s.fresh g)))
    (u.meter.ch_read hb.snd (depends r (fun z => s.aux g 1 z.1))),← u.meter.read_prod hb,
    subtract]
  exact (congrArg (fun z => cadd z (neg u.meter r.bits)) h).trans (read_neg u.meter r)

theorem old_side (p : Reg (s.P N l)) :
    cadd (u.meter.read (fun i => s.old g (p i))) (side u p g) = u.meter.read p := by
  have hb := old_pair (entryPartition g).one_mem p.balanced
  have he : (fun z => (s.coords g 1 z).1) = s.readOut g :=
    funext (s.coords_fst (entryPartition g).one_mem)
  have h := u.meter.read_equiv p.balanced (bodyCoords (s.coords g 1))
  change u.meter.read (fun i => (before (fun z => (s.coords g 1 z).1) (p i),
    s.aux g 1 (p i))) = _ at h
  rw [he] at h
  exact (u.meter.read_prod hb).symm.trans h

include T in
theorem visible_side :
    cadd (visible u (p.prod y hp) g) (side u p g) = neg u.meter y.bits := by
  let r := p.prod y hp
  have hb := old_pair (entryPartition g).one_mem r.balanced.fst
  have ha : u.meter.Ch r.bits (side u p g) :=
    u.meter.ch_read hb.snd (depends r (fun z => s.aux g 1 z.1))
  rw [visible,subtract_add _ r (u.meter.ch_read hb.fst (depends r (fun z => s.old g z.1))) ha]
  change subtract u.meter r
    (cadd (u.meter.read (fun i => s.old g (p i))) (side u p g)) = _
  rw [old_side,subtract,show r.bits = p.bits ∪ y.bits from rfl,neg_sum _ hp]
  have hx := T.ch_on (u.meter.ch_read p.balanced p.dep)
  have hz := T.ch_on (neg_ch u.meter p.bits)
  have hy := T.ch_on (neg_ch u.meter y.bits)
  rw [← (T.block.rotates (Finset.disjoint_coe.mpr hp) hx hz hy).assoc,read_neg,zero_cadd]

theorem minus_sq (y : Reg (Positions l)) :
    size (neg u.meter y.bits) ^ 2 = entropy l := by
  have h := dist_cadd_left (u.meter.read y) (neg u.meter y.bits)
  rw [read_neg,dist_origin_left] at h
  rw [← h,u.meter.size_read_sq y.balanced,u.normalized,one_mul]
  rfl

def beta (s : Packet t ξ) (N l : ℕ) :=
  s.bStar N + √(s.bStar N * (entropy l + s.bStar N))

include T in
theorem local_beta [NeZero N] (hl : 0 < l) :
    let v := visible u (p.prod y hp) g
    (-s.beta N l) ≤ pair v (Q u (p.prod y hp) g) + pair v (side u p g) := by
  intro v
  refine beta_pair (fresh_side g (p.prod y hp)) (positions_pos hl).le
    (s.bStar_nonneg N) ?_ ?_
  · change size (cadd (visible u (p.prod y hp) g) (side u p g)) ^ 2 = _
    rw [visible_side T hp,minus_sq]
  · have e := s.grade_bound T.tensor g (p.prod y hp)
    rw [u.normalized,one_mul,one_mul] at e
    unfold Q v visible subtract
    apply (dist_cadd_le ..).trans
    rw [dist_self,add_zero]
    exact e

end Table.Packet
end
end Tame
