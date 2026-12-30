module
public import Tame.Subdirect

@[expose] public section

/-! Equal coordinate kernels define an invariant block system. One block determines the system. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

variable {K : Subgroup G} {i j : Ω}

def part (K : Subgroup G) (i : Ω) := (d.restriction K i).ker

lemma part_eq : d.part K i = d.part K j ↔
    ∀ n : N, n ∈ K.subgroupOf N → (d.split n i = 1 ↔ d.split n j = 1) := by
  constructor
  · intro h n hn
    change (⟨n,hn⟩ : K.subgroupOf N) ∈ d.part K i ↔
      (⟨n,hn⟩ : K.subgroupOf N) ∈ d.part K j
    rw [h]
  intro h
  ext n
  exact h n.val n.property

lemma invariant_of_mem (he : d.part K i = d.part K j) {g : G} (hg : g ∈ K) :
    d.part K (g • i) = d.part K (g • j) := by
  rw [part_eq]
  intro n hn
  have h := d.part_eq.mp he _ (transport (K.inv_mem hg) hn)
  rw [d.compatible,d.compatible,inv_inv,map_eq_one_iff _ (d.phi _).injective,
    map_eq_one_iff _ (d.phi _).injective] at h
  exact h

lemma invariant (hK : K ⊔ N = ⊤) (he : d.part K i = d.part K j) (g : G) :
    d.part K (g • i) = d.part K (g • j) := by
  obtain ⟨k,hk,e⟩ := d.covers hK g
  rw [← e,← e]
  exact d.invariant_of_mem he hk

def block (K : Subgroup G) : Set Ω := {i | d.part K t.pt = d.part K i}

lemma block_iff (hK : K ⊔ N = ⊤) :
    (t.rep i)⁻¹ • j ∈ d.block K ↔ d.part K i = d.part K j := by
  constructor
  · intro h
    have e := d.invariant (i := t.pt) (j := (t.rep i)⁻¹ • j) hK h (t.rep i)
    rwa [t.move,smul_inv_smul] at e
  · intro h
    have e := d.invariant hK h (t.rep i)⁻¹
    rw [show (t.rep i)⁻¹ • i = t.pt from inv_smul_eq_iff.mpr (t.move i).symm] at e
    exact e

lemma same_parts {H : Subgroup G} (hK : K ⊔ N = ⊤) (hH : H ⊔ N = ⊤)
    (he : d.block K = d.block H) (eq : d.part K i = d.part K j) :
    d.part H i = d.part H j := by
  rw [← d.block_iff hH,← he,d.block_iff hK]
  exact eq

theorem collision [Finite G] [Finite Ω] [Finite S] [IsSimpleGroup S]
    (ha : ¬ IsMulCommutative S) (h : d.Full K) (hK : K ⊔ N = ⊤)
    (hn : K ⊓ N ≠ ⊥) (hp : K ≠ ⊤) : ¬ Injective (d.part K) := by
  intro hi
  have all := simple_product _ ha (d.subdirect h hK hn) hi
  have le : N ≤ K := by
    intro g hg
    obtain ⟨a,ea⟩ := all (d.split ⟨g,hg⟩)
    have eq : a.val = ⟨g,hg⟩ := d.split.injective ea
    exact (show (⟨g,hg⟩:N) ∈ K.subgroupOf N from eq ▸ a.property)
  exact hp ((sup_eq_left.mpr le).symm.trans hK)

lemma no_singletons (hK : K ⊔ N = ⊤) (hi : ¬ Injective (d.part K))
    (i) : ∃ j, j ≠ i ∧ d.part K j = d.part K i := by
  unfold Injective at hi
  push Not at hi
  obtain ⟨j,k,he,hne⟩ := hi
  obtain ⟨g,_,rfl⟩ := d.moves hK k i
  exact ⟨g • j,fun e => hne (MulAction.injective g e),d.invariant hK he g⟩

end Factors

end Tame.Lifting
