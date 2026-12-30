module
public import Tame.Representatives
public import Tame.LiftAlgebra

@[expose] public section

/-! The maps on the old long window, with target the ordinary
short window and the ambient window containing the new one. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame.Aux
open Stage Tower Chi
noncomputable section
variable {H : Stage} {M : H.Motion} {T : Tower M}
  {F : T.Flow} {d : ℝ} {J L K L' K' : T.Lat}
  (hL : (F.act d).Sends L L) (hJ : (F.act d).Sends J K')
  (hkl : K ≤ L) (hj : J ≤ L') {E A X Y B Z W : T.Sub}

theorem kernel_step (hw : Weighted K' E (F.shift d L')) (hs : F.Stable E)
    (hl : L' ≤ L) :
    ((F.act d).win hL hJ).comap ((Lat.trim hkl (le_refl K')).map (E.cut K K')) ≤
      (Lat.trim (le_refl L) hj).comap (E.cut L L') := by
  intro u hu
  obtain ⟨x,rfl⟩ := L.cls_surj J u
  rw [Obj.Hom.mem_comap,Tower.Hom.win_cls,Obj.Hom.mem_map] at hu
  obtain ⟨z,hz,he⟩ := hu
  obtain ⟨y,hy,rfl⟩ := Sub.mem_cut.mp hz
  rw [Lat.trim_cls] at he
  obtain ⟨w,hw₁,hw₂,hw₃⟩ := recover hw hs hl x.prop hy ((L.cls_eq_cls ..).mp he.symm)
  rw [Obj.Hom.mem_comap,Lat.trim_cls]
  exact Sub.mem_cut.mpr ⟨⟨w,hw₁⟩,hw₂,((L.cls_eq_cls ..).mpr hw₃).symm⟩

theorem image_step (hk : K' ≤ K)
    (hA : A ≤ X) (hE : A ≤ E) (hB : B ≤ Y)
    (hX : F.Stable X) (hY : F.Stable Y) (hS : F.Stable E)
    (hw : Weighted K E (F.shift d L))
    (hd : ∀ ⦃z⦄, z ∈ L → z ∈ W → F.act d z ∈ K') :
    ((F.act d).win hL hJ).map (A.cut L J ⊓ (B.cut L J ⊔ W.cut L J)) ≤
      (Lat.trim hkl (le_refl K')).map (X.cut K K' ⊓ Y.cut K K' ⊓ E.cut K K') := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := Obj.Hom.mem_map.mp hu
  obtain ⟨ha,ht⟩ := Obj.Cut.mem_inf.mp hv
  obtain ⟨x,hx,rfl⟩ := Sub.mem_cut.mp ha
  obtain ⟨v₁,h₁,v₂,h₂,he⟩ := Obj.Cut.mem_sup.mp ht
  obtain ⟨y,hy,rfl⟩ := Sub.mem_cut.mp h₁
  obtain ⟨z,hz,rfl⟩ := Sub.mem_cut.mp h₂
  rw [← map_add] at he
  have hnew := hw.lower (hS d (hE hx)) (F.sends_shift d L x.prop)
  obtain ⟨w,hw₁,hw₂,hw₃⟩ := extract hJ hk hY hnew (hB hy) (hd z.prop hz)
    ((L.cls_eq_cls ..).mp he.symm)
  rw [Tower.Hom.win_cls,Obj.Hom.mem_map]
  refine ⟨K.cls K' ⟨_,hnew⟩,⟨⟨?_,?_⟩,?_⟩,Lat.trim_cls ..⟩
  · exact Sub.mem_cut.mpr ⟨_,hX d (hA hx),rfl⟩
  · exact Sub.mem_cut.mpr ⟨⟨w,hw₁⟩,hw₂,((K.cls_eq_cls ..).mpr hw₃).symm⟩
  · exact Sub.mem_cut.mpr ⟨_,hS d (hE hx),rfl⟩

end
end Tame.Aux
