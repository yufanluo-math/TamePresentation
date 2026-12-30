module
public import Tame.BinaryCode
public import Tame.Supply

@[expose] public section

/-! The two replacement costs in Sections 5 and 6. The second reading
retains the address in the first inequality and drops it in the second. -/

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Array
open Rounding
variable {X Z A Y F : Type*} [Flags F] {m : Meter F} [Finite Z] [Finite A] [Nonempty A] [Finite Y]
  [DecidableEq Y]

theorem replacement (ht : m.Tensor) (q : X → Z) (r : Reg (Full X Z A Y))
    (hw : Balanced (fun w => after q (r w)))
    (hty : Balanced (fun w => (before q (r w).1,(r w).2))) :
    dist (m.read (fun w => after q (r w))) (m.read (fun w => (before q (r w).1,(r w).2))) ≤
    2 * √(rate F * (Nat.card A * log (Nat.card Z))) := by
  have : Nonempty Z := ⟨q ((r default).1.1 (Classical.arbitrary A,(r default).2)).1⟩
  have h := distance_code ht r (after q) (fun p => (before q p.1,p.2)) hw hty
    (both q) (recover_both q)
  have hn : 0 < (Nat.card (Main Z A Y × Y) : ℝ) := Nat.cast_pos.mpr hw.card_pos
  have hp : 0 < (Nat.card (A → Z) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [Nat.card_prod (Main Z A Y × Y), Nat.cast_mul, log_mul hn.ne' hp.ne', add_sub_cancel_left,
    Nat.card_fun, Nat.cast_pow, log_pow, ← two_mul] at h
  exact h

theorem grading_cost (ht : m.Tensor) (q : X → Z) (r : Reg (Full X Z A Y))
    (hw : Balanced (fun w => after q (r w)))
    (hb : Balanced (fun w => before q (r w).1)) :
    dist (m.read (fun w => after q (r w))) (m.read (fun w => before q (r w).1)) ≤
    √(rate F * (Nat.card A * log (Nat.card Z))) +
    √(rate F * (log (Nat.card Y) + Nat.card A * log (Nat.card Z))) := by
  have : Nonempty Y := ⟨(r default).2⟩
  have : Nonempty Z := ⟨q ((r default).1.1 (Classical.arbitrary A,(r default).2)).1⟩
  have h := distance_code ht r (after q) (fun p => before q p.1) hw hb (both q)
    (fun u v he => ⟨(recover_both q u v he).1, Prod.mk.inj (recover_both q u v he).2 |>.1⟩)
  have hn : 0 < (Nat.card (Main Z A Y × Y) : ℝ) := Nat.cast_pos.mpr hw.card_pos
  have hp : 0 < (Nat.card (A → Z) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [Nat.card_prod (Main Z A Y × Y), Nat.cast_mul, log_mul hn.ne' hp.ne', add_sub_cancel_left,
    Nat.card_prod (Main Z A Y) Y, Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr hb.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), add_assoc, add_sub_cancel_left, Nat.card_fun,
    Nat.cast_pow, log_pow] at h
  exact h

end Tame.Array
