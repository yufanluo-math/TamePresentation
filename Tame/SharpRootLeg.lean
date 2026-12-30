/- Adapted from OpenAI Math, ShaFiniteness/Thermal/Response/Tail.lean, Apache-2.0.
   Revision 25d68c071b48. Modified to use the fixed-cardinality parameters
   of Tame.SharpCore. See verification/OPENAI-LICENSE. -/
module
public import Tame.SharpResponseTail

@[expose] public section

/-!
## Tangent Zexercise inequalities

For a strike z also read response to the positive excess. This
majorizes (in increments) both zero and the response to the Zsigned
excess. It pays exactly on the strike gate.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Tune} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ) (l : Option ι) {c : ℝ}

/-- Response to the positive excess. -/
def Ztail (c z : ℝ) := r.resp n l c (shift (D.probe none) (-z) ⊔ 0)

/-- Total at any scale. -/
def Zpremium (z : ℝ) := r.ν l ⊤ * D.law l (fun x => max (D.R x - z) 0)

def Z (c : ℝ) := r.resp n l c (D.probe none)

@[simp] lemma Z_bot (c) : r.Z n l c ⊥ = 0 := r.resp_bot ..

lemma Z_gate (hc : 0 < c) {U} (hu : U ∈ D.base) {g} (rg : D.Reads l (indic U) g) :
    r.Z n l c (r.gate n U) = r.ν l ⊤ * D.law l (fun x => g x * D.R x) :=
  r.resp_gate n l hc (D.probe_cap none) (D.probe_lives none) hu (D.reads_R l) rg

@[simp] lemma Ztail_bot (c z) : r.Ztail n l c z ⊥ = 0 := r.resp_bot ..

lemma Ztail_mono (hc : 0 < c) (z) : Monotone (r.Ztail n l c z) := by
  intro x y h
  have t := r.resp_mono n l hc capped_zero (((D.probe_cap none).shift (-z)).sup capped_zero)
    le_sup_right (Seg.mk h)
  simpa [Seg.d] using! t

lemma Ztail_dominates (hc : 0 < c) (z) (I : Seg r.Tan) :
    I.d (r.Z n l c) - z * I.d (r.ν l) ≤ I.d (r.Ztail n l c z) := by
  have cp := (D.probe_cap none).shift (-z)
  refine le_trans ?_ (r.resp_mono n l hc cp (cp.sup capped_zero) le_sup_left I)
  simp only [Seg.d, Z, r.resp_shift n l hc (D.probe_cap none)]
  exact le_of_eq (by ring)

lemma Ztail_gate (hc : 0 < c) (z) {U} (hu : U ∈ D.base) {g} (rg : D.Reads l (indic U) g) :
    r.Ztail n l c z (r.gate n U) =
      r.ν l ⊤ * D.law l (fun x => g x * max (D.R x - z) 0) := by
  have rz := D.reads_anchor l 0
  rw [anchor_zero] at rz
  simp only [sub_eq_add_neg]
  exact r.resp_gate n l hc (((D.probe_cap none).shift _).sup capped_zero)
    (((D.probe_lives none).shift _).sup (lives_zero _))
    hu (((D.reads_R l).shift _).sup rz) rg

lemma Ztail_top (hc : 0 < c) (z) : r.Ztail n l c z ⊤ = r.Zpremium l z := by
  simpa using! r.Ztail_gate n l hc z D.base.top_mem (D.reads_top l)

lemma Ztail_le (hc : 0 < c) (z x) :
    r.Ztail n l c z x ≤ r.Zpremium l z :=
  (r.Ztail_mono n l hc z le_top).trans_eq (r.Ztail_top n l hc z)

lemma Zsigned_le (hc : 0 < c) (z x) :
    r.Z n l c x - z * r.ν l x ≤ r.Ztail n l c z x := by
  simpa [Seg.d] using r.Ztail_dominates n l hc z (Seg.mk (show ⊥ ≤ x from bot_le))

lemma Zexercise (hc : 0 < c) (z) :
    r.Z n l c (r.strike n none z) - z * r.ν l (r.strike n none z) = r.Zpremium l z := by
  have t := (D.reads_R l).ind_cut z
  have s := D.probe_lives none z
  have e := t.law.trans (len_ind _)
  rw [strike, r.Z_gate n l hc s t, r.ν_gate n l s, ← e, mul_left_comm z,
    ← mul_sub, ← Read.mul, ← Read.sub, Zpremium]
  congr 1
  refine Read.congr _ fun x => ?_
  split
  · rename_i h
    rw [one_mul, mul_one, max_eq_left (sub_nonneg.mpr h)]
  · rename_i h
    rw [zero_mul, mul_zero, sub_zero, max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]

lemma Zsigned_eq (hc : 0 < c) (z) {x} (hx : x ≤ r.strike n none z) :
    r.Z n l c x - z * r.ν l x = r.Ztail n l c z x := by
  refine le_antisymm (r.Zsigned_le n l hc z x) ?_
  have t := r.Ztail_dominates n l hc z (Seg.mk hx)
  simp only [Seg.d, Seg.mk_fst, Seg.mk_snd] at t
  linarith [r.Ztail_le n l hc z (r.strike n none z), r.Zexercise n l hc z]


end OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame

