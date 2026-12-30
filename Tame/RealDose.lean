module
public import Tame.FineMesh
public import Tame.SlotReduction
public import Tame.TemplateMotion
public import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

@[expose] public section

/-! Finite charges at all actual places. Dosing commutes with every
gate fixing a row. No auxiliary prime enters into these choices. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame
noncomputable section

theorem Refinement.act {L : Type 1} [RankLat L] (r : Refinement) {t : ℝ} (ht : 0 < t)
    (m : Meter (F L)) (e : Gate) (x : F L) :
    m.act e (r.charge ht x) = r.charge ht (m.act e x) := by
  change push (m.action e) (r.charge ht x) = r.charge ht (push (m.action e) x)
  have a := (m.action e).toPush
  rw [charge,charge,a.push_round,a.push_shift,a.push_dil]

namespace Table
open Packet Polar
variable [TapeTheory] [OpsTheory] {t : Table} {sp : Spectator}
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  (M : Model (t.script sp)) (z : Reg (s.U N l)) (r : Refinement)
  {c : ℝ} (hc : 0 < c) (ρ : ℚ)

theorem Q_lives (g : t.Γ) :
    Lives M.cheapLattice (Q (t.site sp M) z g) := by
  obtain ⟨a,_,ha⟩ := ch_Q (t.site sp M) z g
  rw [← ha]
  exact M.cheap_eval _

def dose (hc : 0 < c) : M.toFS.Dose t.p where
  active := t.eligible sp
  g := r.grid (mul_pos (scale_pos ρ) hc)
  Q v := r.charge (mul_pos (scale_pos ρ) hc) (Q (t.site sp M) z (t.g v))
  supports _ := Levels.supports_round ..
  hi := r.grid_hi _
  cheap v := (((Q_lives M z (t.g v)).dil _).shift _).round _

theorem dose_gate {e : Gate}
    (h : ∀ v, M.meter.act e (Q (t.site sp M) z (t.g v)) = Q (t.site sp M) z (t.g v)) :
    (dose M z r ρ hc).Fixed e := by
  intro v
  rw [← M.action]
  change M.meter.act e (r.charge _ _) = r.charge _ _
  exact (r.act (mul_pos (scale_pos ρ) hc) M.meter e (Q (t.site sp M) z (t.g v))).trans
    (congrArg (r.charge (mul_pos (scale_pos ρ) hc)) (h v))

theorem dose_close {α : ℝ} (e : c = α * scaleOf l) (hf : c * r.mesh.w ≤ 1/2000)
    (ht : ∀ v, let x := Q (t.site sp M) z (t.g v)
               c * dist x (r.g.trim x) ≤ 1/2000) :
    Close (t.site sp M) ρ (dose M z r ρ hc).Q (tuple (t.site sp M) t.g z α)
      (r.cash (scale ρ * c)) := by
  intro v
  unfold tuple
  rw [← e,dil_dil (scale_pos ρ).le hc.le]
  apply (r.near (mul_pos (scale_pos ρ) hc) _ (t.site sp M).normalized).trans
  linarith only [mul_le_mul_of_nonneg_left hf (scale_pos ρ).le,
    mul_le_mul_of_nonneg_left (ht v) (scale_pos ρ).le]

variable {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  (i j : t.I) (f : Mask t.H) (a : Fin N) (σ : t.J)

theorem dose_moves : (dose M (p.prod y hp) r ρ hc).Fixed (move hp i j f a σ) :=
  dose_gate M _ r hc ρ (fun v => move_Q (u := t.site sp M) hp i j f a σ (t.g v))

theorem dose_global : (dose M (p.prod y hp) r ρ hc).Fixed (global hp a σ) :=
  dose_gate M _ r hc ρ (fun v => Q_fixed M.meter (r := p.prod y hp)
    (t.g v) _ (Array.gate_after _ _ _))

end Table
end
end Tame
