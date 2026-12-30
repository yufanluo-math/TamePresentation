module
public import Tame.Switch

@[expose] public section

/-! The two independent readings obtained by shifting the first component
of the additional letter. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv
namespace Tame.Switch
noncomputable section
variable {P S Y X : Type*} [AddGroup S] [Flags X] (m : Meter X)

def addKey (s : S) : Perm S where
  toFun x := x + s
  invFun x := x - s
  left_inv x := add_sub_cancel_right x s
  right_inv x := sub_add_cancel x s

def shiftKey (s : S) : Perm (S × Y) := prodCongrLeft (fun _ => addKey s)

theorem two_readings (W : X) (a s : TapeBits → S) (g : Gate)
    (h : Balanced (fun i => (a i,s i))) (hg : m.act g W = W)
    (ha : ∀ i, a (g i) = a i + s i) :
    2 * pair W (m.read a) ≤ pair W (cadd (m.read s) (m.read a)) := by
  let e : Perm (S × S) := prodCongrRight (fun x => ⟨(fun y => x + y),
    (fun z => -x + z), (fun y => neg_add_cancel_left x y), (fun z => add_neg_cancel_left x z)⟩)
  have he : (fun i => e (a i,s i)) = (fun i => (a i,a (g i))) := by
    ext i
    · rfl
    · exact (ha i).symm
  have hb : Balanced (fun i => (a i,a (g i))) := he ▸ h.equiv e
  have hl := m.read_equiv h e
  rw [he,m.read_prod (r := a) (s := fun i => a (g i)) hb, m.read_prod (r := a) (s := s) h] at hl
  have hm : pair W (m.read (fun i => a (g i))) = pair W (m.read a) := by
    rw [m.read_gate (r := a) h.fst g, ← pair_gateAct m.action g W (m.act g⁻¹ (m.read a))]
    change pair (m.act g W) (m.act g (m.act g⁻¹ (m.read a))) = _
    rw [hg,Meter.act,gateAct_inv_cancel]
  rw [cadd_comm,← hl,two_mul]
  have hle := pair_super W (m.read a) (m.read (fun i => a (g i)))
  rw [hm] at hle
  exact hle

theorem add_control [Finite P] [Fintype S] [Fintype Y] [DecidableEq S] [DecidableEq Y]
    [Nontrivial (Perm (S × Y))] {D R K : Type*}
    (q : Reg (P × (S × Y))) (W : X) (hn : 5 ≤ Nat.card (S × Y)) (he : Even (Nat.card Y))
    (d : P → D) (r : P → R) (w : P → K) (s : P → S)
    (hd : ∀ f : D → Perm (S × Y), m.act (turn q (f ∘ d)) W = W)
    (hw : ∀ f : K → Perm (S × Y), m.act (turn q (f ∘ w)) W = W)
    (π : R ↪ Perm (S × Y)) (hπ : m.act (turn q (π ∘ r)) W = W)
    (hs : ∀ i j, d i = d j → r i = r j → w i = w j → s i = s j)
    (hsa : Balanced (fun i => ((q i).2.1,s (q i).1))) :
    2 * pair W (m.read (fun i => (q i).2.1)) ≤
      pair W (cadd (m.read (fun i => s (q i).1)) (m.read (fun i => (q i).2.1))) := by
  have hx := Separation.controlled (fixes m q W) hn d r w s hd hw π hπ hs
    shiftKey (fun a => Separation.even_repeat he (addKey a))
  apply two_readings m W _ _ _ hsa (show m.act (turn q (shiftKey ∘ s)) W = W from hx)
  intro i
  rw [turn_apply]
  rfl

end
end Tame.Switch
