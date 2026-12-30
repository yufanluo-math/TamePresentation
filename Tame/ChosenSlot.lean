module
public import Tame.TapeInput

@[expose] public section

/-! Even with a common random address, the input letter seen at any
one selected slot is uniform. -/
open OAI.NumberTheory.ShaFiniteness
namespace Tame.Array

variable {X Z A Y : Type*} [DecidableEq A] [DecidableEq Y]

def chosen (a : A) (p : Full X Z A Y) := (p.1.1 (a,p.2)).1

theorem chosen_gate (a : A) (p : Full X Z A Y) (e : Equiv.Perm X) :
    chosen a (gate a e p) = e (chosen a p) := by
  simp [chosen,gate]

theorem chosen_uniform (a : A) {x : TapeBits → Full X Z A Y} (hx : Balanced x) :
    Balanced (fun w => chosen a (x w)) := by
  classical
  apply hx.map_symm
  intro b c
  refine ⟨gate a (Equiv.swap b c), ?_⟩
  intro p
  rw [chosen_gate, ← Equiv.eq_symm_apply]
  simp

theorem gate_agree (a : A) {e f : Equiv.Perm X} (p : Full X Z A Y)
    (h : e (chosen a p) = f (chosen a p)) : gate a e p = gate a f p := by
  refine Prod.ext (Prod.ext (funext fun i => Prod.ext ?_ rfl) rfl) rfl
  by_cases hi : i = (a,p.2)
  · subst i
    simp only [gate, Equiv.coe_fn_mk, ite_true]
    exact h
  · simp [gate, hi]

theorem gate_decode (a : A) (e : Equiv.Perm X) (p q : Full X Z A Y)
    (h : (gate a e p).1 = (gate a e q).1) (hh : p.2 = q.2) : p = q :=
  (gate a e).injective (Prod.ext h hh)

end Tame.Array

namespace Tame.Table.Packet
open Tame.Dyadic Tame.Array

variable {t : Table} {ξ : ℝ} (s : Packet t ξ) {N l : ℕ}

def exceptional (a : Fin N) (p : s.U N l) := ¬ regular (chosen a p).1

theorem exceptional_frac (a : Fin N) (r : Reg (s.U N l)) :
    frac (s.exceptional (l := l) a) ≤ ξ := by
  have hc := (chosen_uniform a r.balanced).fst
  have hp : 0 < (Nat.card (Space t.Γ s.d) : ℝ) := Nat.cast_pos.mpr hc.card_pos
  rw [← r.balanced.prob_eq_frac (s.exceptional (l := l) a)]
  change prob (fun w => ¬ regular (chosen a (r w)).1) ≤ ξ
  rw [prob_not, hc.prob_eq_frac regular, frac]
  have h := (le_div_iff₀ hp).mpr s.adequate.2.2
  linarith

end Tame.Table.Packet
