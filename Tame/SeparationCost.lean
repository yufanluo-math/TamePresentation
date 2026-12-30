module
public import Tame.Opening
public import OAI.NumberTheory.ShaFiniteness.Activation.Route
public import OAI.NumberTheory.ShaFiniteness.FS.Mask
public import OAI.NumberTheory.ShaFiniteness.FS.Paid
public import OAI.NumberTheory.RankCircuits.Place.API

@[expose] public section

/-! The ordinary bundle, the separated bundle and the precise cost of
returning to the ordinary bundle. We sum over rational primes first and
use the actual local different, without a cardinality factor. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR Filter Real NumberField
namespace Tame
noncomputable section

theorem log_identity (K : Type) [Field K] [NumberField K] :
    rdLog K = rootLog K := by rw [rdLog,rootLog,Nat.cast_natAbs,Int.cast_abs]

namespace Aux
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D : Script} {W : WC D.wt} [W.Sound] {s : Stamp} (P : Plate D W s)
  (w : ℝ) {X : P.obj.Cut}

theorem enlarge {X : P.obj.Cut} (hx : P.Good X) :
    (P.can w).price X ≤ (P.sep w).price X := by
  have hi := (P.can w).integral_enlarge _ P.enf_fin P.le_enf
  have h := hi.map_inj (fun _ _ e => e) X
  change (P.can w).deg X ≤ (P.sep w).deg (P.obj.id.map X) at h
  rwa [Stage.Obj.Hom.id_map,(hx.can w).price,(hx.sep w).price,WithBot.coe_le_coe] at h

theorem sep_move (hf : P.Full) (hx : P.Good X) (g : D.Br → Gate) :
    (P.sep w).price X ≤ (P.sep w).price ((P.act (D.gates g)).map X) := by
  have h := (hf.integral_sep (D.good_gates g) (D.costs_gates g)
    (w := w) (w' := w) (by rw [add_zero])).map_inj (P.gates_bijective _).1 X
  rwa [(hx.sep w).price,((hx.map hf (D.rat_gates _)).sep w).price,WithBot.coe_le_coe] at h

theorem local_back (ha : s.t = s.a) (X : P.obj.Cut) (v : FinPlace D.K) :
    -(6 * len X) * diffLog D.K v.1 ≤ (P.red v X).idx (P.base v) (P.enf v) := by
  have h := (P.red v X).idx_anti_right (P.enf v) (P.ram v)
  rw [Tower.Sub.idx_down,P.rank_red,Stamp.ram,ha] at h
  have h' : 6 * s.a * diffLog D.K v.1 / s.a = 6 * diffLog D.K v.1 := by
    have := s.pos.ne'
    field_simp
  rw [h'] at h
  rw [Tower.Sub.idx_comm]
  linarith only [h]

theorem drop_back (ha : s.t = s.a) (X : P.obj.Cut) :
    -(6 * len X) * rootLog D.K ≤ (P.can w).drop P.enf X := by
  classical
  let J := (mem_cofinite.mp (cofinite_unram D.K)).toFinset
  have h (q : Nat.Primes) (hq : q ∉ J) : Unram D.K q := by
    simpa [J] using hq
  let B := J.sigma (fun q => (Finset.univ : Finset (FinEmb D.K q)))
  have he : ∀ v ∉ B, P.enf v = P.base v := by
    rintro ⟨q,v⟩ hv
    exact P.enf_eq (h q (by simpa [B] using hv))
  rw [← log_identity,rdLog_sum J h,Finset.mul_sum,(P.can w).drop_sum P.enf B he,Finset.sum_sigma]
  apply Finset.sum_le_sum
  intro q _
  calc
    _ = ∑ v : FinEmb D.K q, D.wt ⟨q,v⟩ * (-(6 * len X) * diffLog D.K q) := by
      rw [← Finset.sum_mul,D.sum_wt,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (local_back P ha X ⟨q,v⟩) (W.pos _).le

theorem moved_lower (ha : s.t = s.a) (hf : P.Full) (hx : P.Good X)
    (hn : 0 ≤ (P.can w).price X) (g : D.Br → Gate) :
    -(6 * len ((P.act (D.gates g)).map X)) * rootLog D.K ≤
      (P.can w).price ((P.act (D.gates g)).map X) := by
  have h₁ := hn.trans ((enlarge P w hx).trans (sep_move P w hf hx g))
  rw [(P.can w).price_drop P.enf P.enf_fin ((hx.map hf (D.rat_gates _)).can w)]
  exact (drop_back P w ha _).trans (le_add_of_nonneg_left h₁)

end Aux
end
end Tame
