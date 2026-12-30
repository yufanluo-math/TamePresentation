module
public import Tame.WindowMaps

@[expose] public section

/-! The two error terms in a single lifting step. The long-window
term is a difference, essential for the subsequent summation. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame.Aux
open Stage Tower Chi
noncomputable section
variable {H : Stage} [H.Full] {M : H.Motion} {T : Tower M}
  {F : T.Flow} {d : ℝ} {J L K L' K' : T.Lat}
  {E E' A A' X Y B W : T.Sub}

theorem window_bound
    (hL : (F.act d).Sends L L) (hJ : (F.act d).Sends J K')
    (hkl : K ≤ L) (hj : J ≤ L') (hl : L' ≤ L) (hk : K' ≤ K)
    (hA : A ≤ X) (hE : A ≤ E) (hB : B ≤ Y) (ht : A' ≤ A) (ht' : A' ≤ E')
    (hX : F.Stable X) (hY : F.Stable Y) (hS : F.Stable E) (hS' : F.Stable E')
    (hw : Weighted K E (F.shift d L)) (hw' : Weighted K' E' (F.shift d L'))
    (hd : ∀ ⦃z⦄, z ∈ L → z ∈ W → F.act d z ∈ K') :
    let U := B.cut L J ⊔ W.cut L J
    gap (A.cut L L') (E'.cut L L') ≤
      gap (X.cut K K' ⊓ Y.cut K K' ⊓ E.cut K K') (E'.cut K K') +
      (gap (A.cut L J) U - gap (A'.cut L J) U) := by
  intro U
  have hm : (Lat.trim (le_refl L) hj).map (A.cut L J) = A.cut L L' :=
    A.rigid.cut_right hj
  rw [← hm]
  refine two_maps _ ((F.act d).win hL hJ) (Lat.trim hkl (le_refl K')) U _ _ _
    (Sub.cut_mono ht _ _) ?_ (image_step hL hJ hkl hk hA hE hB hX hY hS hw hd)
    (inf_le_right.trans (kernel_step hL hJ hkl hj hw' hS' hl))
  apply ((Lat.trim (le_refl L) hj).gc _ _).mp
  have e : (Lat.trim (le_refl L) hj).map (A'.cut L J) = A'.cut L L' :=
    A'.rigid.cut_right hj
  rw [e]
  exact Sub.cut_mono ht' _ _

end
end Tame.Aux
