module
public import Tame.EdgeLift

@[expose] public section

/-! A full lift meeting the chief factor nontrivially determines a subdirect product. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

variable {K : Subgroup G}

def restriction (K : Subgroup G) (i : Ω) : K.subgroupOf N →* S :=
  (d.proj i).comp (K.subgroupOf N).subtype

lemma transport {g : G} (hg : g ∈ K) {n : N} (hn : n ∈ K.subgroupOf N) :
    actN N g n ∈ K.subgroupOf N :=
  K.mul_mem (K.mul_mem hg hn) (K.inv_mem hg)

lemma shift_label {g : G} {n : N} {i : Ω} :
    d.split (actN N g n) (g • i) = d.label g (g • i) (d.split n i) := by
  rw [d.compatible,inv_smul_smul]; rfl

include d in
lemma covers (hK : K ⊔ N = ⊤) (g : G) :
    ∃ k ∈ K, ∀ i : Ω, k • i = g • i := by
  obtain ⟨k,hk,n,hn,e⟩ := mem_sup_of_normal_right.mp
    (show g ∈ K ⊔ N by rw [hK]; exact mem_top _)
  refine ⟨k,hk,fun i => ?_⟩
  rw [← e,mul_smul,d.trivial ⟨n,hn⟩]

include d in
lemma moves (hK : K ⊔ N = ⊤) (i j : Ω) : ∃ k ∈ K, k • i = j := by
  obtain ⟨k,hk,he⟩ := d.covers hK (t.rep j * (t.rep i)⁻¹)
  have hi : (t.rep i)⁻¹ • i = t.pt := inv_smul_eq_iff.mpr (t.move i).symm
  exact ⟨k,hk,by rw [he,mul_smul,hi,t.move]⟩

lemma normal_projection (h : d.Full K) :
    (d.restriction K t.pt).range.Normal := by
  constructor
  rintro _ ⟨n,rfl⟩ s
  obtain ⟨k,hk,ek⟩ := h s
  refine ⟨⟨actN N k n.val,transport hk n.property⟩,?_⟩
  change d.split (actN N (k:G) n.val) t.pt = MulAut.conj s (d.split n.val t.pt)
  rw [d.compatible,t.loop_stab,ek,mem_stabilizer_iff.mp (t.stab.inv_mem k.property)]

lemma bot_of_projection (hK : K ⊔ N = ⊤) (he : (d.restriction K t.pt).range = ⊥) :
    K ⊓ N = ⊥ := by
  apply (K ⊓ N).eq_bot_iff_forall.mpr
  intro a ha
  let n : N := ⟨a,ha.2⟩
  suffices n = 1 by exact congrArg Subtype.val this
  apply d.split.injective
  rw [map_one]
  funext i
  obtain ⟨k,hk,ek⟩ := d.moves hK i t.pt
  have hn : d.split (actN N k n) t.pt = 1 :=
    (d.restriction K t.pt).range.eq_bot_iff_forall.mp he _
      ⟨⟨actN N k n,transport hk (show n ∈ K.subgroupOf N from ha.1)⟩,rfl⟩
  rw [← ek,shift_label] at hn
  exact (d.label k (k • i)).injective (hn.trans (map_one _).symm)

lemma subdirect [IsSimpleGroup S] (h : d.Full K) (hK : K ⊔ N = ⊤) (hn : K ⊓ N ≠ ⊥)
    (i : Ω) : Surjective (d.restriction K i) := by
  have he := (d.normal_projection h).eq_bot_or_eq_top.resolve_left
    (fun e => hn (d.bot_of_projection hK e))
  obtain ⟨k,hk,rfl⟩ := d.moves hK t.pt i
  intro s
  obtain ⟨a,ha⟩ := (MonoidHom.range_eq_top.mp he) ((d.label k (k • t.pt)).symm s)
  refine ⟨⟨actN N k a.val,transport hk a.property⟩,?_⟩
  change d.split (actN N k a.val) (k • t.pt) = s
  change d.split a.val t.pt = _ at ha
  rw [shift_label,ha,MulEquiv.apply_symm_apply]

end Factors

end Tame.Lifting

