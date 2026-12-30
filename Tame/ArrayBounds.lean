module
public import Tame.ChosenSlot
public import Tame.RareChange
public import Tame.ReadingDistance

@[expose] public section

/-! All three finite-reading estimates of Sections 5 and 6 for the actual
single-position packet. Everything before passage to the translated flags. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real

namespace Tame.Table.Packet
open Tame.Dyadic Tame.Array Tame.Rounding
noncomputable section

variable {t : Table} {ξ : ℝ} (s : Packet t ξ)
  {N l : ℕ} {X : Type*} [Flags X] {m : Meter X}

def interchange {A B C : Type*} : (A × B) × C ≃ (A × C) × B where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem old_y_balanced (g : t.Γ) {x : TapeBits → s.U N l} (hx : Balanced x) :
    Balanced (fun w => (s.old g (x w).1,(x w).2)) := by
  let e : s.P N l ≃ _ := bodyCoords (s.coords g 1)
  have h := (hx.equiv ((e.prodCongr (Equiv.refl (Positions l))).trans interchange)).fst
  have he : (fun z => (s.coords g 1 z).1) = s.readOut g :=
    funext (s.coords_fst (entryPartition g).one_mem)
  change Balanced (fun w => (before (fun z => (s.coords g 1 z).1) (x w).1,(x w).2)) at h
  rw [he] at h
  exact h

def bStar (N : ℕ) := N * log (Nat.card s.Out)

theorem replace_bound [NeZero N] (ht : m.Tensor) (g : t.Γ) (r : Reg (s.U N l)) :
    dist (m.read (fun w => s.fresh g (r w)))
      (m.read (fun w => (s.old g (r w).1,(r w).2))) ≤
      2 * √(rate X * s.bStar N) := by
  have h := replacement ht (s.readOut g) r (fresh_balanced g r.balanced)
    (s.old_y_balanced g r.balanced)
  rw [Nat.card_fin] at h
  exact h

theorem grade_bound [NeZero N] (ht : m.Tensor) (g : t.Γ) (r : Reg (s.U N l)) :
    dist (m.read (fun w => s.fresh g (r w))) (m.read (fun w => s.old g (r w).1)) ≤
      √(rate X * s.bStar N) + √(rate X * (log (Nat.card (Positions l)) + s.bStar N)) := by
  have h := grading_cost ht (s.readOut g) r (fresh_balanced g r.balanced)
    (old_balanced g r.balanced.fst)
  rw [Nat.card_fin] at h
  exact h

theorem correct_bound (ht : m.Tensor) (a : Fin N) (i j : t.I) (f : Mask t.H)
    (u : t.J) (r : Reg (s.U N l)) :
    dist (m.read (fun w => (Array.gate a (act (t.gate i j f u) 0) (r w)).1))
      (m.read (fun w => (change i j f a u (r w)).1)) ≤
      2 * √(rate X * (log 2 + ξ * log (Nat.card (Positions l)))) := by
  let e : Equiv.Perm s.Letter := act (t.gate i j f u) 0
  let U : Equiv.Perm (s.U N l) := Array.gate a e
  let W : Equiv.Perm (s.U N l) := change i j f a u
  have : Finite (s.P N l) := r.balanced.fst.finite
  apply rare_change ht r (fun p => (U p).1) (fun p => (W p).1)
    (r.balanced.equiv U).fst (r.balanced.equiv W).fst (s.exceptional a)
    Prod.snd _ _ (s.exceptional_frac a r)
  · intro p h
    exact congrArg Prod.fst (gate_agree a p (corrected_regular i j f u _ (not_not.mp h)))
  · intro p q h h'
    rw [gate_decode a e p q h h']

end
end Tame.Table.Packet
