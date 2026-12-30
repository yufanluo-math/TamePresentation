module
public import Tame.ActualTests

@[expose] public section

/-! Corrected gates in the registers. Their action is inverse to the
substitution on tape bits. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame.Table.Packet
open Tame.Polar Tame.Dyadic Tame.Switch
noncomputable section
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {X : Type*} [Flags X] (m : Meter X)
  {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hpy : Disjoint p.bits y.bits) (i j : t.I) (f : Mask t.H)
  (a : Fin N) (u : t.J)

def move : Gate := ((p.prod y hpy).gate (change i j f a u))⁻¹

theorem base_invariant {P A : Type*} (r : Reg P) (b : P → A)
    (e : Equiv.Perm P) (hb : Balanced (fun k => b (r k))) (he : ∀ x, b (e x) = b x) :
    m.act (r.gate e)⁻¹ (m.read (fun k => b (r k))) = m.read (fun k => b (r k)) := by
  rw [← m.read_gate hb]
  simp only [Reg.gate_apply,he]

theorem Q_fixed {r : Reg (s.U N l)} (g : t.Γ) (e : Equiv.Perm (s.U N l))
    (he : ∀ x, s.fresh g (e x) = s.fresh g x) :
    m.act (r.gate e)⁻¹ (subtract m r (m.read (fun k => s.fresh g (r k)))) =
      subtract m r (m.read (fun k => s.fresh g (r k))) := by
  rw [subtract,act_add,base_invariant m r _ _ (fresh_balanced g r.balanced) he,
    act_neg m (r.gate_on e).inv]

theorem pads_fixed :
    m.act (move hpy i j f a u) (Dread m p i j f) = Dread m p i j f :=
  base_invariant m (p.prod y hpy) (fun k => pads i j f s.code k.1) _
    (symbols_balanced i j f p.balanced).fst (change_pads i j f s.code a u)

theorem prior_fixed :
    m.act (move hpy i j f a u)
      (m.read (fun k => Prefix.first a.val (symbols i (p k)))) =
      m.read (fun k => Prefix.first a.val (symbols i (p k))) := by
  have hs := symbols_balanced (s := s) i j f p.balanced
  refine base_invariant m (p.prod y hpy) (fun k => Prefix.first a.val (symbols i k.1))
    (change i j f a u) (Prefix.first_balanced hs a.val).snd ?_
  intro k
  funext b
  exact change_other i j f a b.val (fun h => (Nat.ne_of_lt b.property) (congrArg Fin.val h)) u k

theorem path_invariant (h : ℝ) :
    m.act (move hpy i j f a u) (Apath m p i j f h a.val) = Apath m p i j f h a.val := by
  unfold Apath Prefix.path
  rw [act_add,act_scale,prior_fixed]
  exact congrArg (fun b => cadd (dil h b) _) (pads_fixed m hpy i j f a u)

theorem switched_read {b : Bit} (hf : f 1 = 1) (hb : t.bit i j f u = b) :
    m.act (move hpy i j f a u) (m.read (fun k => symbols i (p k) a + b • y k)) =
    m.read (fun k => symbols i (p k) a) := by
  subst b
  let q := p.prod y hpy
  let e : Equiv.Perm (s.U N l) := change i j f a u
  let r := fun k => symbols i (q k).1 a + t.bit i j f u • (q k).2
  have hs := (symbols_balanced (s := s) i j f p.balanced).snd.apply a
  have hr : Balanced r := by
    have h : (fun k => symbols i (q (q.gate e k)).1 a) = r := by
      funext k
      rw [Reg.gate_apply]
      exact change_target i j f a hf u _
    rw [← h]
    exact hs.gate (q.gate e)
  change m.act (q.gate e)⁻¹ (m.read r) = _
  rw [← m.read_gate hr]
  apply congrArg m.read
  funext k
  unfold r
  rw [Reg.gate_apply]
  exact change_switch i j f a hf u _

end
end Tame.Table.Packet
