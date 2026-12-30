module
public import Tame.Routed
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Action

@[expose] public section

/-! The losses in the ordinary window can be averaged even when
the recoding depends on the embedding. Unramifiedness is used here. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits
namespace Tame.Aux
noncomputable section
variable [TapeTheory] {D : Script} (S : FS D) (j : S.menu)
  {p : Nat.Primes} (hu : Unram D.K p) (w : FinEmb D.K p) (g : D.Br → Gate)

include hu in
theorem gate_spec :
    (critical S j).Spec (critical S j) ((S.slot j).act (D.gates g)) ⟨p,w⟩
      ((S.slot j).hot ⟨p,w⟩ (D.gates g)) :=
  ⟨(S.slot j).sync (D.rat_gates g) _ _ _,(S.full j).sends_base_unram (D.rat_gates _) hu
    ((D.good_gates g).integralAt _)⟩

abbrev old (d : ℝ) := (critical S j).trace ⟨p,w⟩ d ∘ routed S j g

variable {d : ℝ} (hd : 0 ≤ d)

include hd in
theorem old_grade : Grade (d * j.val.width) (old S j w g d) :=
  ((critical S j).grade_trace ⟨p,w⟩ hd).comp (routed_embed S j g).toGrade

include hu hd in
theorem loss_transport (X Y : S.states) :
    Terminal.loss (old S j w g d) X Y = Terminal.loss ((critical S j).trace ⟨p,w⟩ d)
      (S.realize j X) (S.realize j Y) := by
  have hl : Function.LeftInverse ((S.slot j).act (D.gates g⁻¹)) ((S.slot j).act (D.gates g)) := by
    intro z
    rw [← Stage.Obj.Hom.mul_apply,← (S.slot j).act_gates_mul,inv_mul_cancel]
    simp
  have he := (gate_spec S j hu w g).dist_trace_map (gate_spec S j hu w g⁻¹)
    hl hd (S.realize j X) (S.realize j Y)
  have h' := Terminal.loss_invariant (old_grade S j w g hd)
    (((critical S j).grade_trace ⟨p,w⟩ hd).comp (S.embed_realize j).toGrade)
    (x := X) (y := Y) he
  rw [h',Terminal.loss,Terminal.loss,Function.comp_apply,(S.embed_realize j).sup]
  rfl

include hu hd in
theorem average_loss (a : FinEmb D.K p → D.Br → Gate) {X Y : S.states}
    (hx : S.Cheap X) (hy : S.Cheap Y) :
    ∑ w, D.g⁻¹ * Terminal.loss (old S j w (a w) d) X Y ≤
      value S j (X ⊓ Y) + value S j (X ⊔ Y) - value S j X - value S j Y := by
  simp_rw [loss_transport S j hu _ _ hd]
  exact price_rebate S j hx hy p d

end
end Tame.Aux
