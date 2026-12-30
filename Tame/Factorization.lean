module
public import Tame.FactorAction

@[expose] public section

/-! A nonabelian chief factor is the full power of a simple quotient. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

variable (N : Subgroup G) [N.Normal] (M : Subgroup N) [M.Normal]
variable (r : Transversal G (Positions N M))

def coordinates : N →* (Positions N M → (N ⧸ M)) where
  toFun a i := coord N M r i a
  map_mul' x y := by funext i; exact map_mul (coord N M r i) x y
  map_one' := by funext i; exact map_one (coord N M r i)

theorem coord_inj (hr : r.pt = origin N M) (hc : IsChief N)
    [Nontrivial (N ⧸ M)] : Injective (coordinates N M r) := by
  let K := (coordinates N M r).ker
  have norm : (K.map N.subtype).Normal := by
    constructor
    rintro _ ⟨n,hn,rfl⟩ g
    refine ⟨actN N g n,?_,rfl⟩
    change coordinates N M r (actN N g n) = 1
    funext i
    change coord N M r i (actN N g n) = 1
    have hn' : coord N M r (g⁻¹ • i) n = 1 :=
      congrFun (show coordinates N M r n = 1 from hn) _
    rw [coord_action N M r hr,hn',map_one]
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases hc.2 _ norm (map_subtype_le _) with e|e
  · apply K.eq_bot_iff_forall.mpr
    intro n hn
    apply Subtype.ext
    exact (K.map N.subtype).eq_bot_iff_forall.mp e _ ⟨n,hn,rfl⟩
  · have top : (⊤ : Subgroup N) ≤ K := by
      rw [← map_subtype_le_map_subtype (G' := N),e,Subgroup.map_top,subtype_range]
    obtain ⟨a,ha⟩ := exists_ne (1 : N ⧸ M)
    obtain ⟨n,rfl⟩ := coord_surj N M r r.pt a
    have e1 : coordinates N M r n = 1 := top (mem_top n)
    exact (ha (congrFun e1 r.pt)).elim

theorem simple_noncomm (hr : r.pt = origin N M) (hc : IsChief N)
    [Nontrivial (N ⧸ M)] (ha : ¬ IsMulCommutative N) : ¬ IsMulCommutative (N ⧸ M) := by
  intro h
  apply ha
  rw [isMulCommutative_iff]
  intro a b
  apply coord_inj N M r hr hc
  rw [map_mul,map_mul]
  funext i
  exact isMulCommutative_iff.mp h _ _

noncomputable def factorize [Finite G] (hr : r.pt = origin N M) (hc : IsChief N)
    [IsSimpleGroup (N ⧸ M)] (ha : ¬ IsMulCommutative N) : Factors N r (N ⧸ M) where
  phi := gate N M r hr
  split := MulEquiv.ofBijective (coordinates N M r)
    ⟨coord_inj N M r hr hc,
      simple_product _ (simple_noncomm N M r hr hc ha) (coord_surj N M r)
        (coord_distinct N M r hr)⟩
  trivial := acts_trivially N M
  compatible := coord_action N M r hr

end Tame.Lifting

