module
public import Tame.WindowBound
public import Tame.TransportPrice

@[expose] public section

/-! A single coordinate chart for all embeddings. The slot and the
charged history are fixed while the branch permutation varies. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits
namespace Tame.Aux
noncomputable section
variable [TapeTheory] [FlagTheory.{1}] {D : Script} {S : FS D} {p : Nat.Primes}
  {R : S.Dose p} {j : S.menu}

structure Chart (R : S.Dose p) (j : S.menu) where
  r : Refinement
  x : S.State
  cheap : Lives S.cheapLattice x
  c : ℝ
  pos : 0 < c
  a : FinEmb D.K p → D.Br → Gate
  grid : R.g = r.grid pos
  match_branch : ∀ w σ (i : Fin (r.grid pos).n),
    (S.slot j).branch σ (routed S j (a w) (r.mesh.W x (i.val+1))) =
    (S.slot j).branch σ (S.realize j (cut (R.Q (VPlace.mk (D.emb w σ))) (r.grid pos i.succ)))

namespace Chart
variable (C : Chart R j) (w : FinEmb D.K p)

abbrev v : FinPlace D.K := ⟨p,w⟩
abbrev E := C.r.mesh.W C.x
abbrev W := C.r.g.W C.x
abbrev gridCuts (z : VPlace D.K p) (i : Fin (C.r.grid C.pos).n) : S.tape.Cut :=
  (cut (R.Q z) (C.r.grid C.pos i.succ) : S.states).val

abbrev L (j : S.menu) := (S.slot j).base (v w)
abbrev K (R : S.Dose p) (j : S.menu) := (R.can j j.val.width).base (v w)

def path (k : Fin ((C.r.grid C.pos).n+1)) :=
  S.bases ((C.r.grid C.pos).rush C.gridCuts k) j (v w)

abbrev red (X : S.states) := (S.slot j).red (v w) (routed S j (C.a w) X)
abbrev oldMap (d : ℝ) := old S j w (C.a w) d
abbrev after (d : ℝ) := R.bar j w d ∘ routed S j (C.a w)

theorem e_cheap (i : ℕ) : S.Cheap (C.E i) := by
  unfold E Mesh.W
  split_ifs
  · exact S.cheap_top
  · exact S.mem_cheapLattice.mp (C.cheap _)
  · exact S.cheap_bot

theorem w_cheap (k : ℕ) : S.Cheap (C.W k) := by
  rw [W,← C.r.align]
  exact C.e_cheap _

theorem red_mono : Monotone (C.red w) :=
  fun _ _ h => (S.slot j).red_mono (v w) ((routed_embed S j _).mono h)

theorem stable {X} (h : S.Cheap X) : ((S.slot j).flow (v w)).Stable (C.red w X) :=
  (S.slot j).stable_red _ (routed_mask S j _ h).cal.stable

theorem path_zero : C.path w 0 = L w j := by rw [path,Levels.rush_zero];rfl

theorem path_last : C.path w (Fin.last _) = K w R j := by
  have he : R.hist = (C.r.grid C.pos).rounds C.gridCuts := by
    rw [FS.Dose.hist,C.grid]
    exact S.charges_eq ..
  unfold path
  rw [← Levels.rounds,← he]
  rfl

theorem track : Chi.Track ((S.slot j).flow (v w)) (C.r.grid C.pos) (C.path w)
    (fun i => C.red w (C.E (i.val+1))) := by
  refine S.track j R.active w (C.r.grid C.pos) C.gridCuts
    (fun _ _ => S.tie.split _ (S.good _)) (fun i => routed S j (C.a w) (C.E (i.val+1)))
    (fun i => (routed_mask S j _ (C.e_cheap _)).split)
    (fun i => (routed_mask S j _ (C.e_cheap _)).cal.stable) (fun i σ => C.match_branch w σ i)

include C in
theorem shrink : K w R j ≤ L w j := by
  rw [← C.path_last w,← C.path_zero w]
  exact (C.track w).shrink _

theorem weight (k : Fin ((C.r.grid C.pos).n+1)) (i : ℕ)
    (hl : k.val ≤ i) (hr : i ≤ k.val+1) :
    Chi.Weighted (K w R j) (C.red w (C.E i))
      ((S.slot j).shift (v w) (-(C.r.grid C.pos k)) (L w j)) := by
  rw [← C.path_last w,← C.path_zero w]
  exact weighted_at (E := fun i => C.red w (C.E i)) (C.track w) (C.r.grid_hi C.pos)
    ((C.red_mono w).comp_antitone (C.r.mesh.W_anti _)) (fun i => C.stable w (C.e_cheap i))
    k i hl hr

end Chart
end
end Tame.Aux
