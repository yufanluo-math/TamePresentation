module
public import Tame.ExactTrack

@[expose] public section

/-! Lifting on representatives. Only the upper half of the weighted
lattice estimate is used to control the kernel. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame.Aux
open Stage Tower Chi
noncomputable section
variable {H : Stage} {M : H.Motion} {T : Tower M}
  {F : T.Flow} {d : ℝ} {J L K L' K' : T.Lat} {E X : T.Sub}

theorem recover (hw : Weighted K' E (F.shift d L')) (hs : F.Stable E)
    (hl : L' ≤ L) {x y : T} (hx : x ∈ L) (hy : y ∈ E) (he : F.act d x - y ∈ K') :
    ∃ z ∈ L, z ∈ E ∧ x - z ∈ L' := by
  obtain ⟨a,ha,_,h⟩ := hw.upper he
  rw [F.mem_shift,← sub_add_eq_sub_sub,map_sub,← Tower.Hom.mul_apply,← F.add,
    neg_add_cancel,F.zero,Tower.Hom.one_apply] at h
  refine ⟨F.act (-d) (y+a),?_,hs _ (E.sg.add_mem hy ha),h⟩
  simpa using L.sub_mem hx (hl h)

theorem extract (hJ : (F.act d).Sends J K') (hk : K' ≤ K)
    (hs : F.Stable X) {x y z : T} (hx : F.act d x ∈ K) (hy : y ∈ X)
    (hz : F.act d z ∈ K') (he : x - (y + z) ∈ J) :
    ∃ w ∈ K, w ∈ X ∧ F.act d x - w ∈ K' := by
  have hh : F.act d x - F.act d y ∈ K' := by
    have h := hJ he
    rw [sub_add_eq_sub_sub,map_sub,map_sub] at h
    simpa using K'.add_mem h hz
  exact ⟨_,by simpa using K.sub_mem hx (hk hh),hs d hy,hh⟩

end
end Tame.Aux
