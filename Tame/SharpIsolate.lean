/- Adapted from OpenAI Math, ShaFiniteness/Thermal/Purity/Draw.lean, Apache-2.0.
   Revision 25d68c071b48. Modified to use the fixed-cardinality parameters
   of Tame.SharpCore. See verification/OPENAI-LICENSE. -/
module
public import Tame.SharpPurityDraw

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FixedPacking
namespace Draw
variable {L ι : Type*} [Lattice L] [Fintype ι] (d : Draw L ι)
theorem isolateAt [BoundedOrder L] {cost} (h : Budget cost)
    {A : ℝ} (cheap : cost ⊤ ≤ A) (total : d.mass ⊤ = 1)
    {e : ℝ} (pos : 0 < e) (small : e ≤ 1) :
    ∃ I, 0 < d.mass I ∧ cost I ≤ (A+2) * d.mass I ∧
      ∀ J ≤ I, ∀ i, d.post I i * d.mass J ≤ d.color i J + e * d.mass I := by
  let rat J := (cost J - d.perfect J) / d.mass J
  let s := rat '' {J | 0 < d.mass J}
  let c := sInf s
  have bd : BddBelow s := by
    use -1
    rintro _ ⟨J,hj,rfl⟩
    exact (le_div_iff₀ hj).mpr (by linarith [d.perfect_le J, h.nn J])
  have low J : c * d.mass J ≤ cost J - d.perfect J := by
    rcases (d.mass_nn J).eq_or_lt with g|g
    · rw [← g, mul_zero]; linarith [d.perfect_le J, h.nn J]
    · exact (le_div_iff₀ g).mp (csInf_le bd ⟨J,g,rfl⟩)
  have hi : c ≤ A := by
    have a := low ⊤
    rw [total, mul_one] at a
    linarith [d.perfect_nn ⊤]
  have ne : s.Nonempty := ⟨_,⊤,one_pos.trans_eq total.symm,rfl⟩
  obtain ⟨_,⟨I,hI,rfl⟩,near⟩ := exists_lt_of_csInf_lt ne
    (show c < c + e^2 by simpa using pow_pos pos 2)
  change 0 < d.mass I at hI
  have m := ((div_lt_iff₀ hI).mp near).le
  refine ⟨I,hI,?_,?_⟩
  · have sq : e^2 ≤ 1 := pow_le_one₀ pos.le small
    linear_combination m + d.mass I * hi + d.mass I * sq + d.perfect_le I
  let slack J := cost J - d.score J (d.post I) - c * d.mass J
  have b : Budget slack := by
    constructor
    · intro J
      unfold slack
      linarith [low J, d.perfect_ge J (d.post I)]
    · intro J x hx
      unfold slack
      linear_combination h.split J hx - c * d.mass_split J hx - d.score_split J hx (d.post I)
  have t : slack I ≤ e^2 * d.mass I := by
    unfold slack
    change cost I - d.perfect I - _ ≤ _
    linear_combination m
  intro J sub i
  have v := (b.mono sub).trans t
  unfold slack at v
  apply le_of_mul_le_mul_left _ (mul_pos two_pos pos)
  linear_combination d.gap_test J (d.post I) i e + low J + v + e^2 * d.budget.mono sub

end Draw
end OAI.NumberTheory.ShaFiniteness.FixedPacking

