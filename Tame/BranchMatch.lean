module
public import Tame.Chart

@[expose] public section

/-! Reading a plate after recoding separately on each branch. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits
namespace Tame.Aux
noncomputable section
variable [TapeTheory] {D : Script} (S : FS D) (j : S.menu)
  (g h : D.Br → Gate) (X Y : S.states)

theorem routed_branch (σ : D.Br) :
    (S.slot j).branch σ (routed S j g X) =
      (S.slot j).branch σ (S.realize j (S.motion (g σ) X)) := by
  rw [routed,S.realize_motion,(S.slot j).branch_act _ (D.rat_gates _),
    (S.slot j).branch_vert _ (Op.rat_gate _)]
  rfl

theorem routed_eq (he : ∀ σ, S.motion (g σ) X = S.motion (h σ) Y) :
    routed S j g X = routed S j h Y := by
  apply ((S.tie.split j (S.good X)).map (D.rat_gates g)).eq_of_branch_eq
    ((S.tie.split j (S.good Y)).map (D.rat_gates h))
  intro σ
  exact (routed_branch S j g X σ).trans
    ((congrArg (fun Z => (S.slot j).branch σ (S.realize j Z)) (he σ)).trans
      (routed_branch S j h Y σ).symm)

theorem routed_const (a : Gate) :
    routed S j (fun _ => a) X = ((S.slot j).vert (Op.gate a)).map (S.realize j X) := rfl

end
end Tame.Aux

namespace Tame.Table
open Aux Packet
noncomputable section
variable {t : Table} {sp : Spectator}

theorem datum_label (sp : Spectator) (w : FinEmb t.L t.p) (σ : t.J) :
    t.g (VPlace.mk ((t.script sp).emb w σ)) = localRow (t.embEquiv.symm w) σ := by
  have e : (t.script sp).emb w σ = t.emb (t.embEquiv.symm w * σ) := by
    have he : t.emb (t.embEquiv.symm w) = w := t.embEquiv.apply_symm_apply w
    exact congrArg (fun z => (t.script sp).emb z σ) he.symm
  rw [e];rfl

end
end Tame.Table
