module
public import Harbater.Working
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy

@[expose] public noncomputable section
namespace Harbater.Window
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

section General
variable {P : Probe} {T : P.C} {I : Type*}

lemma cost_now {p : {T' : P.C} → (T' ⟶ T) → Prop} (h : p (𝟙 _)) :
    Probe.cost p = 0 :=
  nonpos_iff_eq_zero.mp ((Probe.cost_le (𝟙 _) h).trans (P.loss_id _).le)

lemma pay_many (q : I → {T' : P.C} → (T' ⟶ T) → Prop)
    (s : Finset I) (c : I → ℝ≥0∞)
    (stable : ∀ i ∈ s, ∀ {T'} (a : T' ⟶ T), q i a → ∀ {T''} (b : T'' ⟶ T'), q i (b ≫ a))
    (pay : ∀ i ∈ s, ∀ {T'} (a : T' ⟶ T), Probe.cost (fun b => q i (b ≫ a)) ≤ c i) :
    Probe.cost (fun a => ∀ i ∈ s, q i a) ≤ ∑ i ∈ s, c i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact le_of_eq (cost_now (by simp))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm]
    have e := ih (fun j hj => stable j (Finset.mem_insert_of_mem hj))
      (fun j hj => pay j (Finset.mem_insert_of_mem hj))
    refine le_trans (Probe.cost_bind (fun a => ∀ j ∈ s, q j a) ?_) (add_le_add e le_rfl)
    intro T' a ha
    refine le_trans (Probe.cost_mono ?_) (pay i (Finset.mem_insert_self ..) a)
    intro T'' b hb j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hb
    · exact stable j (Finset.mem_insert_of_mem hj) _ (ha j hj) _

end General

variable {U' : R.sat.C} {x : R.B.up.L U (cyc m)} {A B : Mask R k m D}

omit [NeZero m] in
lemma fits.pull (hx : fits k D x) (a : U' ⟶ U) : fits k D (R.B.up.pull a x) :=
  Privacy.read.pull hx a

lemma occurs.pull (hx : occurs k D x A) (a : U' ⟶ U) :
    occurs k D (R.B.up.pull a x) A := by
  have h := (showMask R k m D A).part.res a hx
  rwa [Privacy.res_cls] at h

lemma span_falls (hx : fits k D x) (a : U' ⟶ U) :
    spanLabel k D (R.B.up.pull a x) ≤ spanLabel k D x :=
  (span_le (hx.pull a)).mpr (((span_le hx).mp le_rfl).pull a)

lemma expense (hx : fits k D x) (ha : spanLabel k D x ≤ A) (B : Mask R k m D) :
    Probe.cost (P := R.sat) (fun a => spanLabel k D (R.B.up.pull a x) ≤ B) ≤
      edefect (showMask R k m D A) (showMask R k m D B) := by
  have h : edefect (showMask R k m D A) (showMask R k m D B) =
      Probe.h (showMask R k m D A).part (showMask R k m D B).part := erk_proj_eq _ _
  rw [h]
  refine le_trans (Probe.cost_mono ?_) (Probe.cost_le_h _ ((span_le hx).mp ha))
  intro V a h
  apply (span_le (hx.pull a)).mpr
  rwa [Privacy.res_cls] at h

#print axioms pay_many
#print axioms expense

variable [R.World]
open Tame
variable {E : Level} {i j : Bool} {n : ℕ} {V : Cut Pole} {r : Cut ℝ}
  {xs : E.G → R.B.up.L U (cyc m)} {w : Place E}

def along (xs : E.G → R.B.up.L U (cyc m)) (a : U' ⟶ U) :=
  fun g => R.B.up.pull a (xs g)

omit [NeZero m] [R.World] in
@[simp] lemma along_comp {U'' : R.sat.C}
    (xs : E.G → R.B.up.L U (cyc m)) (a : U' ⟶ U) (b : U'' ⟶ U') :
    along xs (b ≫ a) = along (along xs a) b := by
  funext g; simp [along]

lemma Current.pull (hx : Current k i j n r xs) (a : U' ⟶ U) :
    Current k i j n r (along xs a) :=
  fun g => ⟨(hx g).1.pull a, (span_falls (hx g).1 a).trans (hx g).2⟩

lemma Via.pull (hy : Via k D i V xs w) (a : U' ⟶ U) :
    Via k D i V (along xs a) w := by
  obtain ⟨y,hf,hs,hr⟩ := hy
  refine ⟨R.B.up.pull a y,hf.pull a,(span_falls hf a).trans hs,?_⟩
  intro g l he u v
  exact hr g l he (R.B.up.fwd a u) (R.B.up.fwd a v)

#print axioms Via.pull

end Harbater.Window
