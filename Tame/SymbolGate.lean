module
public import Tame.Symbols

@[expose] public section

/-! A corrected gate fixes the prefix and adds the shared position
to precisely one symbol, on the prescribed bit class. -/

namespace Tame.Table
open Tame.Array Tame.Dyadic
noncomputable section
variable {t : Table} {d : Shape} {k : ℕ} {Z A Y : Type}
  (i j : t.I) (f : Mask t.H) (code : t.Raw ↪ Pad k)
  [DecidableEq A] [DecidableEq Y]

def change (a : A) (u : t.J) : Equiv.Perm (t.Roll d k Z A Y) :=
  Array.gate a (corrected i j f u)

theorem change_pads (a : A) (u : t.J) (p : t.Roll d k Z A Y) :
    pads i j f code (change i j f a u p).1 = pads i j f code p.1 :=
  by
    funext l
    by_cases h : l = (a,p.2)
    · subst l
      simp [pads, change, Array.gate, corrected_pad]
    · simp [pads, change, Array.gate, h]

theorem change_after (a : A) (u : t.J) (q : t.X d k → Z) (p : t.Roll d k Z A Y) :
    after q (change i j f a u p) = after q p :=
  gate_after a _ _ _

variable [Fintype Y] [AddCommGroup Y] [Module Bit Y]

theorem change_other (a b : A) (h : b ≠ a) (u : t.J) (p : t.Roll d k Z A Y) :
    symbols i (change i j f a u p).1 b = symbols i p.1 b := by
  simp [symbols, offset, change, Array.gate, h]

theorem change_target (a : A) (hf : f 1 = 1) (u : t.J) (p : t.Roll d k Z A Y) :
    symbols i (change i j f a u p).1 a = symbols i p.1 a + t.bit i j f u • p.2 := by
  have h (y : Y) :
      visibleBit i ((change i j f a u p).1.1 (a,y)).1 • y =
        visibleBit i (p.1.1 (a,y)).1 • y +
          (if y = p.2 then t.bit i j f u • y else 0) := by
    by_cases hy : y = p.2
    · subst y
      simp [change, Array.gate, corrected_bit i j f hf, add_smul]
    · simp [change, Array.gate, hy]
  simp only [symbols, Pi.add_apply, offset, h, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' _ p.2, ite_eq_left (Finset.mem_univ _), add_assoc]
  rfl

theorem change_switch (a : A) (hf : f 1 = 1) (u : t.J) (p : t.Roll d k Z A Y) :
    symbols i (change i j f a u p).1 a + t.bit i j f u • (change i j f a u p).2 =
      symbols i p.1 a := by
  rw [change_target i j f a hf]
  change symbols i p.1 a + t.bit i j f u • p.2 + t.bit i j f u • p.2 = _
  rw [add_assoc, ← add_smul, ZModModule.add_self, zero_smul, add_zero]

end
end Tame.Table
