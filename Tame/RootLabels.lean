module
public import Tame.FreeEdges

@[expose] public section

/-! Loops in the lifted subgroup recover every adjusted non-tree label. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

def rootImage (K : Subgroup G) : Subgroup d.image :=
  (K.subgroupOf t.stab).map d.phi.rangeRestrict

def Full (K : Subgroup G) : Prop :=
  ∀ s : S, ∃ h : t.stab, (h:G) ∈ K ∧ d.phi h = MulAut.conj s

lemma full_of_root (K : Subgroup G) (h : d.rootImage K = ⊤) : d.Full K := by
  intro s
  let z : d.image := ⟨MulAut.conj s,d.inner_le ⟨s,rfl⟩⟩
  have hz : z ∈ d.rootImage K := h.symm ▸ mem_top z
  obtain ⟨g,hg,he⟩ := hz
  exact ⟨g,hg,congrArg Subtype.val he⟩

def reaches (K : Subgroup G) (i : Ω) : Prop :=
  ∃ w : G, w ∈ K ∧ w • t.pt = i ∧ d.label w i = 1

lemma reaches_all (T : Tree x t) (a : Fin m → N)
    (hf : ∀ e ∈ T.B, d.label (liftTuple N x a e.1) e.2 = 1) :
    ∀ i, d.reaches (span (liftTuple N x a)) i := by
  let y := liftTuple N x a
  apply T.connected
  · exact ⟨1,one_mem _,one_smul G _,by simp [label]⟩
  intro e he h
  obtain ⟨w,hw,hp,hq⟩ := h
  have back : (y e.1)⁻¹ • e.2 = (x e.1)⁻¹ • e.2 := by
    rw [show y e.1 = (a e.1:G) * x e.1 from rfl,mul_inv_rev,mul_smul,d.inv_trivial]
  refine ⟨y e.1*w,mul_mem (mem_span _ _) hw,?_,?_⟩
  · rw [mul_smul,hp,← back,smul_inv_smul]
  · rw [label_mul,back,hq,mul_one]
    exact hf e he

lemma tag_recovered (K : Subgroup G) (hr : ∀ i, d.reaches K i)
    {g : G} (hg : g ∈ K) (i) : d.tag g i ∈ d.rootImage K := by
  obtain ⟨w,hw,wp,wq⟩ := hr i
  obtain ⟨z,hz,zp,zq⟩ := hr (g⁻¹ • i)
  have winv : w⁻¹ • i = t.pt := inv_smul_eq_iff.mpr wp.symm
  let a : t.stab := ⟨w⁻¹ * g * z,by
    rw [mem_stabilizer_iff,mul_smul,zp,mul_smul,smul_inv_smul,winv]⟩
  refine ⟨a,K.mul_mem (K.mul_mem (K.inv_mem hw) hg) hz,?_⟩
  apply Subtype.ext
  change d.phi a = d.label g i
  rw [← t.loop_stab a]
  change d.label (w⁻¹*g*z) t.pt = _
  have wi := d.label_inv w i
  rw [winv,wq,inv_one] at wi
  rw [label_mul,label_mul,wi,inv_inv,wp,mul_inv_rev,inv_inv,mul_smul,wp,zq,one_mul,mul_one]

lemma full_of_adjusted [Finite Ω] (T : Tree x t) (a : Fin m → N)
    (hf : ∀ e ∈ T.B, d.label (liftTuple N x a e.1) e.2 = 1)
    (f : Fin T.count → d.image) (hg : span f = ⊤)
    (he : ∀ k, f k =
      d.tag (liftTuple N x a (T.order k).val.1) (T.order k).val.2) :
    d.Full (span (liftTuple N x a)) := by
  apply d.full_of_root
  apply top_unique
  rw [← hg,span_le]
  intro k
  rw [he]
  exact d.tag_recovered _ (d.reaches_all T a hf) (mem_span _ _) _

end Factors

end Tame.Lifting

