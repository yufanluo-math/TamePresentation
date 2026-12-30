/- Adapted for Lean 4.36.0 by the TamePresentation project. See THIRD-PARTY.md. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basic
public import OAI.NumberTheory.ShaFiniteness.Flags.Sub

/-!
# Upper cuts of a cone sum

On a maximal flat we can test inequalities between cuts in a classical
probability space (or here, a finite measure space). We use this to compute
the thresholds of a two-flag sum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X] {S : Set X}

/-- The (distributive) complete sublattice corresponding to a maximal flat. -/
def MaxFlat.lattice [CutTheory X] (h : MaxFlat S) : CompleteSublattice (Obj X) :=
  .ofClosed {U | ind U ∈ S} h.patch.bot_mem h.patch.top_mem
    (fun {_ _} => h.patch.sup_mem) (fun {_ _} => h.patch.inf_mem) (h.closed.preimage continuous_ind)

lemma MaxFlat.mem_lattice [CutTheory X] (h : MaxFlat S) {U : Obj X} :
    U ∈ h.lattice ↔ ind U ∈ S := Iff.rfl

namespace ScoreLaw

variable {μ : Measure (X → ℝ)} {c : ℝ} (h : ScoreLaw S μ c)
include h

lemma seen_mono {U V} (hu : ind U ∈ S) (hv : ind V ∈ S) (le : U ≤ V) :
    seen U ≤ᵐ[μ] seen V := by
  have e := h.seen_inf hu hv
  rw [inf_eq_left.mpr le] at e
  filter_upwards [e] with ω he hw
  exact (he.mp hw).2

lemma seen_le_iff [CutTheory X] (hs : MaxFlat S)
    {U V} (hu : ind U ∈ S) (hv : ind V ∈ S) (hc : c ≠ 0 := by exact one_ne_zero) :
    seen U ≤ᵐ[μ] seen V ↔ U ≤ V := by
  refine ⟨fun le => ?_, h.seen_mono hu hv⟩
  apply inf_eq_left.mp
  apply eq_of_len_eq inf_le_left
  apply mul_left_cancel₀ hc
  rw [← h.measure_seen (hs.patch.inf_mem hu hv), ← h.measure_seen hu]
  apply measureReal_congr
  refine (h.seen_inf hu hv).trans ?_
  filter_upwards [le] with ω hω
  exact ⟨fun hw => hw.1, fun hw => ⟨hw, hω hw⟩⟩

end ScoreLaw

end OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]

lemma inf_le_cut_cadd (x y : X) (a b : ℝ) :
    cut x a ⊓ cut y b ≤ cut (cadd x y) (a + b) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  have hu := hs.cut_mem hx a
  have hv := hs.cut_mem hy b
  apply (h.seen_le_iff hs (hs.patch.inf_mem hu hv) (hs.cut_mem hz _)).mp
  filter_upwards [h.seen_inf hu hv, h.seen_cut hx a, h.seen_cut hy b, h.seen_cut hz (a+b),
    h.ae_cadd hx hy] with ω h₀ h₁ h₂ h₃ e hw
  exact h₃.mpr ((add_le_add (h₁.mp (h₀.mp hw).1) (h₂.mp (h₀.mp hw).2)).trans_eq e.symm)

lemma cut_cadd_le (x y : X) {s t : ℝ} (hst : s < t) :
    cut (cadd x y) t ≤ ⨆ a, cut x a ⊓ cut y (s - a) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  let U a := cut x a ⊓ cut y (s - a)
  let V := ⨆ a, U a
  have hu a : ind (U a) ∈ S := hs.patch.inf_mem (hs.cut_mem hx a) (hs.cut_mem hy _)
  have hv : ind V ∈ S := hs.lattice.iSup_mem (f := U) hu
  have hr : ∀ᵐ ω ∂μ, ∀ a : ℚ, (a : ℝ) ≤ ω x → s - a ≤ ω y → ω ∈ seen V := by
    rw [ae_all_iff]
    intro a
    have repr := (h.seen_inf (hs.cut_mem hx (a : ℝ)) (hs.cut_mem hy (s - a))).trans
      ((h.seen_cut hx _).inter (h.seen_cut hy _))
    filter_upwards [repr, h.seen_mono (hu (a : ℝ)) hv (le_iSup U (a : ℝ))] with ω e hω
    exact fun ha hb => hω (e.mpr ⟨ha, hb⟩)
  apply (h.seen_le_iff hs (hs.cut_mem hz t) hv).mp
  filter_upwards [hr, h.ae_cadd hx hy, h.seen_cut hz t] with ω hr e hω hw
  have ht : t ≤ ω (cadd x y) := hω.mp hw
  obtain ⟨a, ha, hb⟩ := exists_rat_btwn (show s - ω y < ω x by linarith)
  exact hr a hb.le (by linarith)

omit [CutTheory X] [ScoreTheory X] in
lemma le_cut_of_forall_lt {x : X} {U : Obj X} {t : ℝ} (h : ∀ s, s < t → U ≤ cut x s) :
    U ≤ cut x t :=
  ge_of_tendsto ((isFil_cut x).left t |>.mono Set.Iio_subset_Iic_self)
    (mem_of_superset self_mem_nhdsWithin h)

lemma cut_cadd (x y : X) (t : ℝ) :
    cut (cadd x y) t = ⨅ s < t, ⨆ a, cut x a ⊓ cut y (s - a) := by
  refine le_antisymm (le_iInf₂ fun s hs => cut_cadd_le x y hs) ?_
  refine le_cut_of_forall_lt fun s hs => iInf₂_le_of_le s hs <| iSup_le fun a => ?_
  simpa using inf_le_cut_cadd x y a (s - a)

end OAI.NumberTheory.ShaFiniteness
