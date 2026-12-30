module
public import Tame.BlockCode

@[expose] public section

/-! Recorded coordinates on representative factors determine every lift. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

variable (J : Subgroup G) {K H : Subgroup G}

lemma fixed_on_reps {β : Ω → MulAut S} (hb : d.Describes J K β) (n : N)
    (hn : ∀ q, d.split n (d.point J q) = 1) (hz : ∀ a : N, a ∈ K.subgroupOf N →
      actN N (n:G) a ∈ K.subgroupOf N) (a : N) (ha : a ∈ K.subgroupOf N) :
    actN N (n:G) a = a := by
  apply d.split.injective
  funext i
  have hp (q) : d.split (actN N (n:G) a) (d.point J q) = d.split a (d.point J q) := by
    change d.split (n * a * n⁻¹) (d.point J q) = _
    rw [map_mul,map_mul,map_inv,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,hn,inv_one,
      one_mul,mul_one]
  rw [← hb _ (hz a ha) i,hp,hb a ha i]

lemma trivial_on_reps [IsSimpleGroup S] (hs : ¬ IsMulCommutative S)
    {β : Ω → MulAut S} (hb : d.Describes J K β) (hp : ∀ i, Surjective (d.restriction K i))
    (n : N) (hn : ∀ q, d.split n (d.point J q) = 1)
    (hz : ∀ a : N, a ∈ K.subgroupOf N → actN N (n:G) a ∈ K.subgroupOf N) :
    n = 1 := by
  apply d.split.injective
  rw [map_one]
  funext i
  change d.split n i = 1
  apply simple_faithful hs
  rw [map_one]
  apply DFunLike.ext
  intro s
  obtain ⟨a,rfl⟩ := hp i s
  have e := d.compatible (n:G) a.val i
  rw [d.fixed_on_reps J hb n hn hz a.val a.property,d.inv_trivial] at e
  rw [← d.label_inner n i]
  exact e.symm

theorem entry_unique [IsSimpleGroup S] (hs : ¬ IsMulCommutative S)
    {β : Ω → MulAut S} (hb : d.Describes J K β) (hp : ∀ i, Surjective (d.restriction K i))
    (he : K.subgroupOf N = H.subgroupOf N) (g : G) (a b : N)
    (ha : (a:G) * g ∈ K) (hv : (b:G) * g ∈ H)
    (h : ∀ q, d.split a (d.point J q) = d.split b (d.point J q)) :
    a = b := by
  apply mul_inv_eq_one.mp
  apply d.trivial_on_reps J hs hb hp
  · intro q
    rw [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,h,mul_inv_cancel]
  · intro n hn
    have h₁ := transport (H.inv_mem hv) (show n ∈ H.subgroupOf N by rw [← he]; exact hn)
    rw [← he] at h₁
    rw [show ((a*b⁻¹:N):G) = ((a:G)*g) * ((b:G)*g)⁻¹ by
      rw [coe_mul,coe_inv]; group, map_mul,MulAut.mul_apply]
    exact transport ha h₁

end Factors

end Tame.Lifting

