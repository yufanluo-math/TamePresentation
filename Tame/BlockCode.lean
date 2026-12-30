module
public import Tame.Blocks
public import Tame.DiagonalTools

@[expose] public section

/-! The graph automorphisms and a distinguished block determine the intersection. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

variable (J : Subgroup G)

abbrev Classes := Set.range (d.part J)

def cls (i : Ω) : d.Classes J := ⟨_,i,rfl⟩

noncomputable def point (q : d.Classes J) : Ω := q.property.choose

lemma point_spec (q : d.Classes J) : d.part J (d.point J q) = q.val :=
  q.property.choose_spec

lemma point_cls (i) : d.part J (d.point J (d.cls J i)) = d.part J i :=
  d.point_spec J _

def Describes (K : Subgroup G) (β : Ω → MulAut S) : Prop :=
  ∀ (n : N), n ∈ K.subgroupOf N →
    ∀ i, β i (d.split n (d.point J (d.cls J i))) = d.split n i

variable {K H : Subgroup G}

theorem encode (hJ : J ⊔ N = ⊤) (hK : K ⊔ N = ⊤) (e : d.block J = d.block K)
    (hs : ∀ i, Surjective (d.restriction K i)) :
    ∃ β : Ω → MulAut S, d.Describes J K β := by
  choose β hβ using fun i => compare_quotients _ _ (hs (d.point J (d.cls J i))) (hs i)
    (d.same_parts hJ hK e (d.point_cls J i))
  exact ⟨β,fun n hn i => hβ i ⟨n,hn⟩⟩

theorem decode [Finite G] [Finite S] [IsSimpleGroup S] [Finite Ω]
    (ha : ¬ IsMulCommutative S) (hJ : J ⊔ N = ⊤) (hK : K ⊔ N = ⊤)
    (e : d.block J = d.block K) (hs : ∀ i, Surjective (d.restriction K i))
    {β} (hb : d.Describes J K β) {n : N}
    (he : ∀ i, β i (d.split n (d.point J (d.cls J i))) = d.split n i) :
    n ∈ K.subgroupOf N := by
  have hi : Injective (fun q : d.Classes J => (d.restriction K (d.point J q)).ker) := by
    intro a b hab
    have h := d.same_parts hK hJ e.symm (i := d.point J a) (j := d.point J b) hab
    rw [point_spec,point_spec] at h
    exact Subtype.ext h
  have surj := simple_product _ ha (fun q => hs (d.point J q)) hi
  obtain ⟨a,ea⟩ := surj (fun q => d.split n (d.point J q))
  have h (q) : d.split a.val (d.point J q) = d.split n (d.point J q) := congrFun ea q
  have eq : a.val = n := by
    apply d.split.injective
    funext i
    rw [← hb a.val a.property i,h,he]
  exact eq ▸ a.property

theorem same_intersection [Finite G] [Finite S] [IsSimpleGroup S] [Finite Ω]
    (ha : ¬ IsMulCommutative S) (hJ : J ⊔ N = ⊤) (hK : K ⊔ N = ⊤) (hH : H ⊔ N = ⊤)
    (e : d.block J = d.block K) (f : d.block J = d.block H)
    (hs : ∀ i, Surjective (d.restriction K i)) (ht : ∀ i, Surjective (d.restriction H i))
    {β} (hb : d.Describes J K β) (hc : d.Describes J H β) :
    K.subgroupOf N = H.subgroupOf N := by
  ext n
  exact ⟨fun hn => d.decode J ha hJ hH f ht hc (hb n hn),
         fun hn => d.decode J ha hJ hK e hs hb (hc n hn)⟩

end Factors

end Tame.Lifting

