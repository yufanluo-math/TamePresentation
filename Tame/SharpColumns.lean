module
public import Tame.SharpUnit
public import Tame.SharpLimit
public import Tame.CommonPair

@[expose] public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv Real
namespace Tame.Column
open Tame.Switch
noncomputable section

open ProbabilityTheory

variable {V F : Type} [Fintype V] {w : V → ℝ} [FlagTheory.{1}]
  {u : Ops.Site w F} (T : TensorModel u)

/-- The exact column statement with the critical logarithmic time.
Both the number of columns and the register sizes are fixed. -/
theorem exact_columns : Coincidence T := by
  classical
  intro P A Z G I _ _ m p z h x e b hm hn hz hx hw
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp (hm.trans hn)
  let _ := Fintype.ofFinite I
  let q := p.prod z h
  obtain ⟨q',g,hd,hg⟩ := clone q
  let a := unit Z
  let root (v : V) (j : TapeBits) := x v (p j)
  let read (v : V) (i : I) := extend q e (x v) (b i)
  have hb (v i) : Balanced (read v i) := extend_balanced _ _ _ _
    ((hx v).prod z.balanced (depends p _) z.dep (Finset.disjoint_coe.mpr h))
  have normal {A : Type} {f : TapeBits → A} (hf : Balanced f) :
      ∃ W : NNReal, displ 0 (dil a (u.meter.read f)) = gaussianReal 0 W := by
    rw [u.meter.law_dil_read hf (unit_pos hz).le,u.normalized, ENNReal.ofReal_one, one_smul]
    exact ⟨_,rfl⟩
  let r (v) : Option I → u.X
    | none => dil a (u.meter.read (root v))
    | some i => dil a (u.meter.read (read v i))
  have r₀ : T.phi (fun v => r v none) = dil a (mean T p x) :=
    T.dilate (fun v => u.meter.read (root v)) a
  have r₁ (i) : T.phi (fun v => r v (some i)) =
      dil a (endpoint T (x := x) h e (b i)) :=
    T.dilate (fun v => u.meter.read (read v i)) a
  let R : Readings T m I := {
    x := r
    center v c := by cases c <;> simp [r, len_dil (unit_pos hz).le, a]
    gaussian v c := by
      cases c with
      | none => exact normal (hx v)
      | some i => exact normal (hb v i)
    diff v i := normalized_diff (u := u) h hx e hz v (b i)
    radius i := by rw [r₀,r₁]; exact normalized_radius T h hx e hz (b i)
    width v := by
      change Nat.card (Set.range (dil a ∘ (fun i => u.meter.read (read v i)))) ≤ m
      rw [Set.range_comp, Nat.card_coe_set_eq]
      exact (Set.ncard_image_le).trans (by rw [← Nat.card_coe_set_eq]; exact hw v)
    bits j := (q' j).bits
    disj := hd
    copy := g
    ch j v c := by
      cases c with
      | none => exact clone_on u.meter (hg j) (fun t => x v t.1) (hx v) a
      | some i =>
        exact clone_on u.meter (hg j) (fun t => (x v t.1,e (b i t.1) t.2)) (hb v i) a
  }
  let t := log m / log (Nat.card I)
  obtain ⟨i,j,hij,he⟩ := R.boundary hm hn
  have eq (k) : R.point t k =
      dil a (cadd (dil (1-(1-t)) (mean T p x))
        (dil (1-t) (endpoint T (x := x) h e (b k)))) := by
    change cadd (dil t (T.phi (fun v => r v none)))
      (dil (1-t) (T.phi (fun v => r v (some k)))) = _
    rw [r₀, r₁, sub_sub_cancel, dil_cadd, dil_comm t a, dil_comm (1-t) a]
  exact ⟨i,j,hij,dil_injective (unit_pos hz) ((eq i).symm.trans (he.trans (eq j)))⟩

end
end Tame.Column
