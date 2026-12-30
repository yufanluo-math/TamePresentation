module
public import Tame.MeanSupport

@[expose] public section

/-! The specified negative of the complete reading, including its
invariance and pairing against arbitrary chamber flags on the register. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame
namespace Polar
noncomputable section
variable {X : Type*} [Flags X] (m : Meter X)

def neg (A : Finset ℕ) := m.dial (-ones A)

theorem neg_ch (A : Finset ℕ) : m.Ch A (neg m A) :=
  m.ch_dial _ (by simp)

theorem complete_ch (A : Finset ℕ) : m.Ch A (m.dial (ones A)) :=
  m.ch_dial _ (by simp)

theorem sum_zero (A : Finset ℕ) : cadd (m.dial (ones A)) (neg m A) = 0 := by
  rw [neg,← m.dial_add,add_neg_cancel,m.dial_zero]

theorem act_neg {A : Finset ℕ} {g : Gate} (hg : g.On A) :
    m.act g (neg m A) = neg m A := by
  apply m.neg
  intro i j
  constructor
  · intro he k hk
    rw [hg.out i hk,hg.out j hk]
    exact he k hk
  · intro he k hk
    simpa only [hg.out i hk,hg.out j hk] using he k hk

theorem act_complete {A : Finset ℕ} {g : Gate} (hg : g.On A) :
    m.act g (m.dial (ones A)) = m.dial (ones A) := by
  apply m.pos
  intro i j
  refine ⟨fun h => hg.agree h,fun h => ?_⟩
  simpa using hg.inv.agree h

theorem neg_pair {A : Finset ℕ} {x : X} (hx : m.Ch A x) :
    pair x (neg m A) = -pair x (m.dial (ones A)) := by
  obtain ⟨z,hz,rfl⟩ := hx
  have h (y : X) (hy : m.act z.gate y = y) :
      pair (m.eval z) y = pair (m.dial z.vec) y := by
    calc
      _ = pair (m.act z.gate (m.dial z.vec)) (m.act z.gate y) := by rw [hy]; rfl
      _ = _ := pair_gateAct ..
  rw [h _ (act_neg m hz.gate),h _ (act_complete m hz.gate),
    pair_comm _ (neg ..),pair_comm _ (m.dial (ones A)), neg,← neg_one_smul ℝ (ones A),
    m.pair_dial_smul,neg_one_mul]

theorem read_neg {P : Type*} (p : Reg P) : cadd (m.read p) (neg m p.bits) = 0 := by
  rw [m.read_reg,sum_zero]

theorem complement_pair {P : Type*} (p : Reg P) {x : X} (hx : m.Ch p.bits x) :
    pair x (neg m p.bits) = -pair x (m.read p) := by
  rw [m.read_reg,neg_pair m hx]

theorem balanced_shift {x u v : X} (hc : cadd u v = 0) (hx : pair x v = -pair x u) :
    pair (cadd x v) v = -pair (cadd x v) u := by
  have hr : Rotates u v x := by
    rw [Rotates,hc,pair_zero_left,pair_comm u,pair_comm v,hx,add_neg_cancel]
  have hs := pair_cadd_right u v
  rw [hc,pair_zero_left] at hs
  rw [pair_cadd_right,hr.cycle.swap,pair_comm v u]
  linarith

theorem eq_translate {x y z : X} (hd : dist x y ≤ size z)
    (hp : pair x z = pair y z + size z^2) : x = cadd y z := by
  have hs := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq_eq] at hs
  apply eq_cadd
  rw [pair_comm y x,pair_comm z x]
  linarith

end
end Polar
end Tame
