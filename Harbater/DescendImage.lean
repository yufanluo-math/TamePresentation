module
public import Harbater.Allocate

@[expose] public noncomputable section
namespace Harbater.Window
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSD BSD.SharedCat BSD.P2
open scoped Classical Cut ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

open Log P3 P3.CoeffMod Realization Box Rect Subobject
open Probe Probe.Stone PairSheet
variable {R : Realization} {k : Bool ↪ ℝ} {m : ℕ} [NeZero m]
  {D : Pole × Pole} {U : R.sat.C}
open Tame
variable [R.World] {E : Level} {i j : Bool} {n : ℕ}
variable {S : Support} {V : Cut Pole} {b c d : Paint E} {p t : Cut ℝ}


variable {r : Cut ℝ} {xs : E.G → R.B.up.L U (cyc m)}

lemma on_mesh {M : ℕ} (hm : 0 < M) :
    0 < deltaQ M ∧ (((M-1:ℕ):ℚ)+1)*deltaQ M = 1 := by
  constructor
  · unfold deltaQ; positivity
  · rw [Nat.cast_sub hm,Nat.cast_one,sub_add_cancel,deltaQ]
    field_simp

/-- The restriction to P of the section pulled back through the old cut B
comes from the restriction of K_P at the twist further decreased by C. -/
theorem descend_image (hb : R.b = 1) (hm : 1 < m) (hij : i ≠ j)
    (hn : 0 < n) (adm : Funded E S n) {M : ℕ} (hM : 0 < M)
    (hr : r+clipR (deltaQ M) ≤ 1)
    (hx : Current k i j n r xs) (hy : Ready k i (well S hn) xs) (g : E.G) :
    let t := clipR (deltaQ M)
    let D₁ := nextBox refBox i (well S hn) t
    let d := picture D₁
    let B := strip i j n g r
    let C := rest i j n g r
    let P := strip i j n g t
    let X := (view R k m D₁).symm (spanLabel k D₁ (xs g))
    push ((Slot.test (film R k m) P).app (d-B.val))
      (pull ((H0 (film R k m)).map (backStep d B)) X) ≤
       incImage (Slot.branch (film R k m) P) (d-B.val) C := by
  intro t D₁ d B C P X
  obtain ⟨hd,he⟩ := on_mesh hM
  have cfg := setup_at hn adm i j hij
  have h := descend hb hm hij cfg.paid cfg.avoid cfg.full cfg.pin cfg.atE cfg.ne
    hr hd (M-1) he hx hy g
  have h' : X ≤ Slot.zone (film R k m) d B C P := by
    have h₀ := (view R k m D₁).symm.monotone h
    rw [coreZone,OrderIso.symm_apply_apply] at h₀
    exact h₀
  have : Mono ((H0 (film R k m)).map (backStep d B)) := (film_good R k m).mono_H0 _
  rw [push_le_iff_le_pull,← Slot.pair_ker]
  refine (pull_mono _ h').trans ?_
  rw [Slot.zone,pull_push_of_mono]

#print axioms descend_image

end Harbater.Window
