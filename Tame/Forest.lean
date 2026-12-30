module
public import Tame.Witness
public import Tame.ArithmeticReadout
public import OAI.NumberTheory.ShaFiniteness.Terminal.Interpolate

@[expose] public section

/-! Adapted from OpenAI Math, ShaFiniteness/Terminal/Interpolate.lean
(Apache-2.0). Here the limits are taken directly on the state readout.
Interpolate all coordinates on one fixed tree. Its projection
defect goes to zero for fixed digit width. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Terminal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology unitInterval
namespace Tame.Aux
noncomputable section
variable [TapeTheory] {D : Script} (S : FS D) {d : ℝ}

theorem digit_lip (hd : 0 < d) (q : Nat.Primes) (x y : S.State) :
    dist (digit S d q x) (digit S d q y) ≤ √d * dist x y := by
  simpa only [Real.coe_toNNReal _ (sqrt_nonneg _)] using
    ((S.grade_readout q hd.le).toPush.lipschitz_push (Y := F (S.V d).obj.Cut)).dist_le_mul x y

theorem digit_chord (hd : 0 < d) (x y : S.State) (t : I) :
    Tendsto (fun q => dist (chord (digit S d q x) (digit S d q y) t) (digit S d q (chord x y t)))
      cofinite (𝓝 0) := by
  have hi := (((S.dist_push_readout_tendsto hd.le x y).const_sub (d * dist x y ^ 2)).const_mul
    ((1 - (t : ℝ)) * t)).sqrt
  rw [sub_self,mul_zero,sqrt_zero] at hi
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) hi
  rw [dist_comm]
  exact Real.le_sqrt_of_sq_le (chord_defect (S.grade_readout q hd.le).toPush.dist_push_sq_le x y t)

theorem tree_limit (hd : 0 < d) {ι : Type*} (A : ι → S.State) (tree : Blend ι) :
    Tendsto (fun q => dist (tree.eval (digit S d q ∘ A)) (digit S d q (tree.eval A)))
      cofinite (𝓝 0) := by
  induction tree with
  | leaf a => simp
  | fork a b t ha hb =>
    have h := ((ha.const_mul (1-(t:ℝ))).add (hb.const_mul (t:ℝ))).add
      (digit_chord S hd (a.eval A) (b.eval A) t)
    rw [mul_zero,mul_zero,add_zero,add_zero] at h
    exact squeeze_zero (fun _ => dist_nonneg) (fun q =>
      (dist_triangle _ (chord (digit S d q (a.eval A)) (digit S d q (b.eval A)) t) _).trans
        (add_le_add (dist_chord_le ..) le_rfl)) h

variable {N : ℕ} {ι : Type*}

omit [TapeTheory] in
theorem tree_witness {L : Type 1} [RankLat L] {dom : Set L} (hdom : IsSublattice dom)
    {p : Fin N → Bool → Link dom} {B : F L} (r e a b : ℝ)
    (f : ι → F L) (good : ι → Prop) [DecidablePred good] (tree : Blend ι)
    (hw : ∀ i, Witness p B (f i) r (if good i then a else b) e) :
    let w := tree.avg (fun i => if good i then 1 else 0)
    Witness p B (tree.eval f) r (w*a+(1-w)*b) e := by
  intro w
  have h := Witness.blend hdom f (fun i => if good i then a else b) hw tree
  have eq : tree.avg (fun i => if good i then a else b) = w*a + (1-w)*b := by
    unfold w
    clear h
    induction tree with
    | leaf i => by_cases hv : good i <;> simp [hv]
    | fork l k t hl hk => rw [Blend.avg,Blend.avg,hl,hk];ring
  exact eq ▸ h

end
end Tame.Aux
