module
public import Harbater.Area
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Specialize
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SharpMatch
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Matches.TransferProof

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

open Log P3 P3.CoeffMod Realization Box Rect Subobject Filter
variable (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]
open Probe Probe.Stone PairSheet
abbrev Mask (D : Pole × Pole) := Subobject ((R.pairSheet k m).obj D)
abbrev showMask (D : Pole × Pole) (x : Mask R k m D) :=
  R.labelChart m (R.pairWindow k D) x

def Visible {D : Pole × Pole} (x : Mask R k m D) : Prop :=
  ∃ U : R.B.up.Privacy, R.q.up ≤ U ∧ showMask R k m D x = U.group R.q.up (cyc m)

lemma visible (hb : R.b = 1) (hm : 1 < m) (D : Pole × Pole)
    {f : Score (Mask R k m D)} (hf : Readable ((R.pairSheet k m).ramp D) f) (t : ℝ) :
    Visible R k m (f.level t) := by
  obtain ⟨u,J,_,_,⟨L⟩⟩ := R.linked_full
  have e : k false ≠ k true := k.injective.ne (by decide)
  obtain ⟨c,hc⟩ := Freeze.exists_calibration L Box.base e
  obtain ⟨F,hF,hcut⟩ := hc D
  let V := J.W.square
  let W := R.pairSheet k m
  let chart := showMask R k m D
  have lab (E : Pole × Pole) (h : E ≤ D) :
      chart (W.cut h) = (F (V.cut h)).up.group R.q.up (cyc m) := by
    rw [hcut E h]
    have e' := Monotone.of_map_inf (R.pairWindow_inf k) h
    refine (R.labelChart_image m (homOfLE e')).trans ?_
    rw [R.pairWindow_as]; rfl
  have top : chart ⊤ = (F ⊤).up.group R.q.up (cyc m) := by
    simpa only [Sheet.cut_refl] using lab D le_rfl
  obtain ⟨φ,scale,hφ⟩ := hF.up.reflect (testLog_pos m) chart
    (R.labelChart_le m) (R.esize_labelChart m) top
    (fun _ => R.labelChart_surj m (le_trans (Privacy.group_mono (hF.up.mono le_top)) top.ge))
  have hx (E : Pole × Pole) (h : E ≤ D) : φ (V.cut h) = W.cut h :=
    R.labelChart_inj m _ ((hφ _).trans (lab E h).symm)
  have hV : V.HasLengths 1 := Freeze.lengths J.W L.standard
  have hW : W.HasLengths 1 := (one_tight R k m hb hm).lengths
  have scales (g : Generator) (a) : φ ((V.ramp D g).level a) = (W.ramp D g).level a := by
    rw [V.ramp_level_eq D (hV.below D),W.ramp_level_eq D (hW.below D),
      rampFamily,rampFamily]
    split
    · have nn : 0 ≤ a⁺ • g.drop :=
        ⟨smul_nonneg (posPart_nonneg _) g.nonneg.1,smul_nonneg (posPart_nonneg _) g.nonneg.2⟩
      rw [V.lower_eq_cut D _ nn,W.lower_eq_cut D _ nn,hx]
    · exact scale.bot
  have bd i : (V.ramp D i).Bounded := ⟨0,1,V.ramp_nonneg D i,V.ramp_le D i⟩
  obtain ⟨a,rfl⟩ := hf
  have h := scale.map_eval bd (g := W.ramp D) (Readable.atom (V.ramp D)) scales a
  rw [← h,SensorScale.level_map]
  exact ⟨_,hF.up.le _,hφ _⟩

#print axioms visible

end Harbater.Window
