module
public import Tame.FlexFunding

@[expose] public section

/-! Adapted from OpenAI Math, ShaFiniteness/Assembly/{Near,Transform,CashOut}.lean
(Apache-2.0). Pass from masks in a single slot to a simultaneous witness.
All estimates apply to the very same dose and the very same digit. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Terminal Real
namespace Tame.Aux
noncomputable section
open Tame.Precision
variable [Precision]

variable [TapeTheory] {D : Script} {p : Nat.Primes} {S : FS D}
  {d P s b : ℝ} {q : Nat.Primes} {N : ℕ}

theorem report_witnessFlex [CrossTheory] (E : Fin N → Bool → StageEvent D p)
    (R : S.Dose p) (j : S.menu) (A : (S.slot j).obj.Cut) (B : Fin N → (S.slot j).obj.Cut)
    (hA : S.Mask j A) (hB : ∀ i, S.Mask j (B i))
    (hfix : ∀ i k v, R.Fixed ((E i k).gate v)) (hs : 0 < s) (hP : 0 < P)
    (hw : j.val.width = s*0.1) (hν : j.val.nu ≤ 0.1)
    (Z H : S.State) (hZ : Lives S.cheapLattice Z) (hz : len Z = 0)
    (hb : dist (shift R.price b) (dil s H) ≤ s/1000)
    (hgain : s/100 ≤ (∑ v, v.weight * pair (R.Q v) Z) +
      pair (indic A) (pushF (S.realize j) Z))
    (ha : R.cost j A + s ≤ P*s/(100*bank)) (hc : ∀ i, R.cost j (B i) + s ≤ P*s/(100*bank))
    (hG : ∀ i k, (E i k).gap R j P A (B i) ≤ D.g * (P*s/(100*bank)))
    (hd : 0 < d) (thin : d ≤ s/10000) (hne : q ≠ p) :
    Witness (fun i k => ((E i k).probe S.toCabinet d hP).link)
      (digit S d q Z) (digit S d q H) (√d/4) (d/100) (d/bank) := by
  obtain ⟨r⟩ := CrossTheory.report R j hne hd hP
  have hx : SimpleOn {z | (S.V d).Good z} (r.flag A) := ⟨r.simple hA,r.good hA⟩
  have hy (i) : SimpleOn {z | (S.V d).Good z} (r.flag (B i)) :=
    ⟨r.simple (hB i),r.good (hB i)⟩
  have hi := inv_pos.mpr hs
  refine ⟨dil s⁻¹ (shift (r.flag A) b),fun i => dil s⁻¹ (shift (r.flag (B i)) b),
    (hx.shift _).dil _,fun i => ((hy i).shift _).dil _,?_,?_,?_⟩
  · apply recenter hd hs _ hb
    apply (r.near hA).trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg d)
    rw [hw]
    linarith only [thin,hs]
  · have ht : len (digit S d q Z) = 0 := by
      rw [digit,(S.grade_readout q hd.le).len_push,hz,mul_zero]
    rw [pair_dil_left hi.le,pair_shift_left,ht,mul_zero,add_zero,le_inv_mul_iff₀ hs]
    exact le_trans (by ring_nf;exact le_rfl)
      ((mul_le_mul_of_nonneg_left hgain hd.le).trans (r.signal hA hZ hz))
  · intro i k
    rw [Link.cost_dil _ hi,Link.cost_shift,inv_mul_le_iff₀ hs]
    have hu : j.val.nu * d ≤ s := by linarith only [mul_le_mul_of_nonneg_right hν hd.le,thin,hs]
    exact ((E i k).fundedFlex R j hP hd r hA (hB i) (hfix i k) hs hu ha (hc i) (hG i k)).trans_eq
      (by ring)

end
end Tame.Aux
