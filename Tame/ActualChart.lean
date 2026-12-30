module
public import Tame.BranchMatch
public import Tame.CostBound

@[expose] public section

/-! Recoding of the actual tuple into one common flag before arithmetic
reduction. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits Real
namespace Tame.Table
open Packet Aux Tame.Polar Tame.Switch
noncomputable section
variable [TapeTheory] [OpsTheory] {t : Table} {sp : Spectator}
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {M : Model (t.script sp)} (T : TensorModel (t.site sp M))
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  (i j : t.I) (f : Mask t.H) (a : Fin N) (z : M.menu) (r : Refinement)
  {c : ℝ} (hc : 0 < c) (ρ : ℚ)

def chart : Chart (dose M (p.prod y hp) r ρ hc) z where
  r := r
  x := Q (t.site sp M) (p.prod y hp) 1
  cheap := Q_lives M _ 1
  c := scale ρ * c
  pos := mul_pos (scale_pos ρ) hc
  a w := coding hp i j f a (t.embEquiv.symm w)
  grid := rfl
  match_branch w σ k := by
    let u := t.site sp M
    let b := VPlace.mk ((t.script sp).emb w σ)
    let ht := mul_pos (scale_pos ρ) hc
    let g := coding hp i j f a (t.embEquiv.symm w) σ
    refine (routed_branch M.toFS z (coding hp i j f a (t.embEquiv.symm w))
      (r.mesh.W (Q u (p.prod y hp) 1) (k.val+1)) σ).trans ?_
    apply congrArg ((M.slot z).branch σ)
    apply congrArg (M.realize z)
    change M.motion g (r.mesh.W (Q u (p.prod y hp) 1) (k.val+1)) =
      cut (r.charge ht (Q u (p.prod y hp) (t.g b))) (r.grid ht k.succ)
    have hh : M.meter.act g (Q u (p.prod y hp) 1) = Q u (p.prod y hp) (t.g b) := by
      refine Eq.trans ?_ (congrArg (Q u (p.prod y hp)) (datum_label (t := t) sp w σ).symm)
      exact coding_Q M.meter hp i j f a (t.embEquiv.symm w) σ
    have H (X Y : M.State) (h : M.meter.act g X = Y) :
        M.motion g (r.mesh.W X (k.val+1)) = cut (r.charge ht Y) (r.grid ht k.succ) := by
      rw [r.cut_charge]
      simp only [Mesh.W,Nat.succ_ne_zero,ite_false,show k.val+1 ≤ r.mesh.n from k.isLt,ite_true]
      have he := congrArg (fun X => cut X (r.mesh.atLevel (k.val+1))) h
      rw [Meter.act,cut_gateAct,M.action] at he
      exact he
    exact H _ _ hh

section
variable {V B : Type} [Fintype V] {wt : V → ℝ} {u : Ops.Site wt B} (T' : TensorModel u)
omit [TapeTheory] [OpsTheory] in
include T' in
theorem recode_first (v σ : t.J) :
    let X := median u y
    u.meter.action (coding hp i j f a v σ) X = u.meter.action (raw hp i j f a v) X := by
  intro X
  have h : u.meter.act (coding hp i j f a v σ) (minusTest (u := u) y) =
      u.meter.act (raw hp i j f a v) (minusTest (u := u) y) := by
    rw [minusTest,act_scale,act_scale,first_image T' hp i j f a v σ]
  have e := congrArg (fun X => cut X 0) h
  simp only [Meter.act,cut_gateAct] at e
  exact e

omit [TapeTheory] [OpsTheory] in
include T' in
theorem recode_second (v σ : t.J) :
    let X := median u y
    u.meter.action (coding hp i j f a v σ) (u.meter.action (tick hp a) X) = u.meter.action (global hp a σ) X := by
  intro X
  have h : u.meter.act (coding hp i j f a v σ)
      (u.meter.act (tick hp a) (minusTest (u := u) y)) =
      u.meter.act (global hp a σ) (minusTest (u := u) y) := by
    rw [minusTest,act_scale,act_scale,act_scale,second_image T' hp i j f a v σ]
  have e := congrArg (fun X => cut X 0) h
  simp only [Meter.act,cut_gateAct] at e
  exact e

end
end
end Tame.Table
