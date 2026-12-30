module
public import Tame.SharpGridLaw
public import OAI.NumberTheory.ShaFiniteness.Flags.Convex

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FixedPacking.Input
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Tune} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
variable (D) (i : ι)


/-- The actual point at the prescribed fraction of the segment. -/
def blendFlag := mix p (D.probe none) (D.probe (some i))

omit [Fintype ι] in
lemma chord_lives : Lives D.base (D.blendFlag i) :=
  ((D.probe_lives (some i)).dil _).cadd ((D.probe_lives none).dil _)

omit [Fintype ι] in
lemma chord_step : Simple (D.blendFlag i) :=
  ((show Simple (D.probe (some i)) from D.step _).dil _).cadd
    ((show Simple (D.probe none) from D.step _).dil _)

omit [Fintype ι] in
lemma chord_bound : InCap (-M p) (M p) (D.blendFlag i) := by
  have e (a : F L) : mix p a a = a := by
    rw [mix, ← dil_add (ρ_pos p).le (θ_pos p).le, ρ_add_θ, dil_one]
  have m {x x' y y' : F L} (hx : x ≤ x') (hy : y ≤ y') :
      mix p x y ≤ mix p x' y' := cadd_mono (dil_mono _ hy) (dil_mono _ hx)
  exact ⟨(e _).symm.trans_le (m (D.probe_bound none).1 (D.probe_bound (some i)).1),
    (m (D.probe_bound none).2 (D.probe_bound (some i)).2).trans_eq (e _)⟩

lemma reads_chord : D.Reads (some i) (D.blendFlag i) (fun w => ρ p * D.X w + θ p * D.R w) := by
  let W := D.wit (some i)
  refine ⟨mix_mem p W.hs W.root W.leg, ?_⟩
  filter_upwards [mix_ae p W.hs W.m W.root W.leg, (D.reads_R (some i)).ae,
    (D.reads_X (some i)).ae] with ω hm hr hx
  exact hm.trans (by rw [hr, hx])

end OAI.NumberTheory.ShaFiniteness.FixedPacking.Input
