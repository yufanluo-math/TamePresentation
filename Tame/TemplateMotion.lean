module
public import Tame.Moving
public import Tame.ActualPlaces

@[expose] public section

/-! Recoding all branches by the very same pair of tests. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame
open Polar Switch
noncomputable section
variable {X P : Type*} [Flags X] (m : Meter X)
def recode (r : Reg P) (e : Equiv.Perm P) := (r.gate e)⁻¹

theorem recode_trans (r : Reg P) (e f : Equiv.Perm P) :
    recode r e * recode r f = recode r (e.trans f) := by
  change (r.gate e)⁻¹ * (r.gate f)⁻¹ = (r.gate (f * e))⁻¹
  rw [map_mul,mul_inv_rev]

theorem recode_read {A : Type*} (r : Reg P) (e : Equiv.Perm P)
    (a : P → A) (h : Balanced (fun i => a (r i))) :
    m.act (recode r e) (m.read (fun i => a (r i))) = m.read (fun i => a (e (r i))) := by
  rw [recode,← m.read_gate h]
  simp only [Reg.gate_apply]

namespace Table.Packet
open Tame.Array Tame.Dyadic
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hp : Disjoint p.bits y.bits) (i j : t.I) (f : Mask t.H) (a : Fin N) (u σ : t.J)

def raw := recode (p.prod y hp) (Array.gate a (act (t.gate i j f u) 0))
def global := recode (p.prod y hp) (Array.gate a (act (t.row σ) 1))
def tick := recode (p.prod y hp) (Array.gate a (act 1 1))

def localRow (u σ : t.J) := t.g (t.atPlace (u * σ))

theorem change_ok : delta i j f u σ ∈ entryPartition (localRow u σ) := by
  rw [localRow,t.g_partition]
  exact t.diagonal i j f u σ

def reindex :=
  recode (p.prod y hp) (Array.rename (relabel (localRow u σ) (delta i j f u σ) 1 1))

def coding := raw hp i j f a u * reindex hp i j f u σ

theorem coding_tick : coding hp i j f a u σ * tick hp a =
    global hp a σ * reindex hp i j f u σ := by
  rw [coding,raw,reindex,tick,global,recode_trans,recode_trans,recode_trans]
  apply congrArg
  ext z : 1
  simp only [Equiv.trans_apply,Array.gate_rename _ _ _ _ (relabel_clock _ _ _ _),Table.branch]

theorem coding_Q :
    m.act (coding hp i j f a u σ)
      (subtract m (p.prod y hp) (m.read (fun k => s.fresh 1 (p.prod y hp k)))) =
    subtract m (p.prod y hp) (m.read (fun k => s.fresh (localRow u σ) (p.prod y hp k))) := by
  let r := p.prod y hp
  have he := s.relabel_read (change_ok i j f u σ) (entryPartition 1).one_mem
  rw [coding,Meter.act,gateAct_mul]
  have hr : m.act (reindex hp i j f u σ)
      (subtract m r (m.read (fun k => s.fresh 1 (r k)))) =
      subtract m r (m.read (fun k => s.fresh (localRow u σ) (r k))) := by
    have hn : m.act (reindex hp i j f u σ) (neg m r.bits) = neg m r.bits :=
      act_neg m (r.gate_on _).inv
    rw [subtract,act_add,hn,reindex,recode_read m r _ (s.fresh 1) (fresh_balanced _ r.balanced)]
    simp only [fresh,Array.after_rename _ _ _ he,subtract]
  change m.act (raw hp i j f a u) (m.act (reindex hp i j f u σ) _) = _
  rw [hr]
  exact Q_fixed m (r := r) _ _ (Array.gate_after _ _ _)

end Table.Packet
end
end Tame
