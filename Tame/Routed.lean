module
public import Tame.CriticalPrice
public import Tame.SeparationCost
public import Tame.RealDose

@[expose] public section

/-! Transport along an arbitrary branch-indexed permutation.
The stability argument adapts OpenAI Math, ShaFiniteness/Activation/Show
(Apache-2.0), without the auxiliary scene. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Stage
namespace Tame.Aux
noncomputable section
variable [TapeTheory] {D : Script} (S : FS D) (j : S.menu) (g : D.Br → Gate)

def routed (X : S.states) := ((S.slot j).act (D.gates g)).map (S.realize j X)

theorem routed_embed : Embed j.val.width (routed S j g) := by
  have h := (((S.slot j).act (D.gates g)).rIso
    ((S.slot j).gates_bijective _)).embed.comp (S.embed_realize j)
  rw [one_mul] at h
  exact h

theorem routed_mask {X : S.states} (h : S.Cheap X) : S.Mask j (routed S j g X) :=
  (mask S j h).map (D.rat_gates _)

@[simp] theorem routed_id (X : S.states) : routed S j 1 X = S.realize j X := by
  simp [routed]

variable [FlagTheory.{1}]

theorem route_fixed (x : S.State) (h : ∀ σ, gateAct S.motion (g σ) x = x) :
    (S.slot j).route g (pushF (S.realize j) x) = pushF (S.realize j) x := by
  apply warp_eq
  intro t
  rw [pushF,(S.embed_realize j).toPush.cut_push]
  apply S.tie.stable_view_bop _ (S.good _) (D.rat_gates _)
  intro σ
  refine (S.inv _).stable_of_supported (D.rat_gates g σ) (Op.supported_gate _) ?_
  rintro _ rfl
  have he := congrArg (fun y => cut y t) (h σ)
  rw [cut_gateAct] at he
  exact (congrArg Subtype.val he).le

theorem routed_pair (x : S.State) (h : ∀ σ, gateAct S.motion (g σ) x = x) (X : S.states) :
    pair (pushF (S.realize j) x) (indic (routed S j g X)) =
      j.val.width * pair x (indic X) := by
  have h' := (S.slot j).pair_route g (pushF (S.realize j) x)
    (pushF (S.realize j) (indic X))
  rw [route_fixed S j g x h] at h'
  have e : (S.slot j).route g (pushF (S.realize j) (indic X)) = indic (routed S j g X) := by
    unfold BAction.route pushF warp indic
    rw [(S.embed_realize j).toPush.push_ind,(warpIso _).toPush.push_ind,warpIso,
      dite_eq_left ((S.slot j).gates_bijective _),Obj.Hom.rIso_apply]
    rfl
  rw [e] at h'
  exact h'.trans ((S.embed_realize j).pair_push ..)

variable [BasicPriceTheory] {p : Nat.Primes} {S} (R : S.Dose p)

theorem fixed_price (h : ∀ σ, R.Fixed (g σ)) (σ) :
    gateAct S.motion (g σ) R.price = R.price := by
  rw [FS.Dose.price,← S.price_act R.active]
  exact congrArg S.price (funext (h σ))

end
end Tame.Aux
