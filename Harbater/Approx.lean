module
public import Harbater.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete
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

open Log P3 P3.CoeffMod Realization Box Rect Subobject
open Probe Probe.Stone PairSheet
variable {R : Realization} {k : Bool ↪ ℝ} {m : ℕ} [NeZero m]
  {D : Pole × Pole} {U : R.sat.C}

/-- A readable majorant of the levels on the closed unit interval. -/
structure Shade (F : ℝ → Mask R k m D) where
  score : Score (Mask R k m D)
  reads : Readable ((R.pairSheet k m).ramp D) score
  zero : ∀ t, t ≤ 0 → score.level t = ⊤
  cover : ∀ t, 0 ≤ t → t ≤ 1 → F t ≤ score.level t

variable {F G : ℝ → Mask R k m D}

def LimitRead (F : ℝ → Mask R k m D) : Prop :=
  ∀ t, 0 ≤ t → t ≤ 1 → F t = ⨅ e : Shade F, e.score.level t

def Shade.meet (u v : Shade F) : Shade F where
  score := u.score ⊓ v.score
  reads := u.reads.inf v.reads
  zero t h := by rw [Score.level_inf,u.zero t h,v.zero t h,inf_top_eq]
  cover t ht ht' := le_inf (u.cover t ht ht') (v.cover t ht ht')

lemma shade_dir (F : ℝ → Mask R k m D) (t : ℝ) :
    Directed (· ≥ ·) (fun e : Shade F => e.score.level t) :=
  fun u v => ⟨u.meet v, inf_le_left, inf_le_right⟩

lemma LimitRead.suffices_sup (h : LimitRead F) {t} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {X A : Mask R k m D} (basis : ∀ e : Shade F, X ≤ A ⊔ e.score.level t) :
    X ≤ A ⊔ F t := by
  rw [h t ht ht',LengthLattice.sup_iInf _ (shade_dir F t)]
  exact le_iInf basis

lemma LimitRead.of_level (h : LimitRead F) {F' : ℝ → Mask R k m D}
    (e : ∀ t, 0 ≤ t → t ≤ 1 → F t = F' t) : LimitRead F' := by
  intro t ht ht'
  apply le_antisymm
  · exact le_iInf fun x => x.cover _ ht ht'
  rw [← e t ht ht',h t ht ht']
  apply le_iInf
  intro x
  let u : Shade F' :=
    ⟨x.score,x.reads,x.zero,fun a ha hb => (e a ha hb).symm.le.trans (x.cover a ha hb)⟩
  exact iInf_le (fun z : Shade F' => z.score.level t) u

lemma represented [R.World] (hb : R.b = 1) (hm : 1 < m) (D : Pole × Pole)
    {p : Rx} (hp : 0 ≤ p) :
    LimitRead (fun t => (R.pairSheet k m).kernel D (t • p)) := by
  let W := R.pairSheet k m
  let G : ℝ → Mask R k m D := fun t => W.kernel D (t • p)
  have hl := (one_tight R k m hb hm).lengths
  intro t ht ht'
  apply le_antisymm
  · exact le_iInf fun e => e.cover _ ht ht'
  rcases eq_or_lt_of_le ht with e | ht
  · subst t
    simp [PairSheet.kernel_eq]
  refine le_trans ?_ (Matches.representation (D := D) hl hp ht ht').symm.le
  refine le_iInf fun u => ?_
  let f : Shade G :=
    ⟨W.scoreRead D u.val,Readable.eval _ u.val.term,
      fun _ ht => Matches.value_top u.val ht,
      fun _ ha hb => Matches.Safe.le hl u.property ⟨ha,hb⟩⟩
  exact iInf_le (fun e : Shade G => e.score.level t) f

#print axioms represented

end Harbater.Window
