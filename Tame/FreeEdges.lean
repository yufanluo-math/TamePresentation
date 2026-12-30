module
public import Tame.SpanningTree
public import Tame.OuterRank
public import Tame.Padding

@[expose] public section

/-! Labels off the tree generate the outer image of the stabilizer. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Tree
variable (T : Tree x t)

abbrev Free := {e : Arcs m Ω // e ∉ T.B}
noncomputable abbrev count := Nat.card T.Free

theorem count_edges [Finite Ω] : m * Nat.card Ω < T.count + Nat.card Ω := by
  classical
  let _ := Fintype.ofFinite Ω
  have e : T.count + T.B.card = m * Nat.card Ω := by
    unfold count Free Arcs
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
      Fintype.card_subtype,Finset.filter_mem_eq_inter,Finset.univ_inter]
    have le := Finset.card_le_univ T.B
    rw [Nat.sub_add_cancel le,Fintype.card_prod,Fintype.card_fin,Nat.card_eq_fintype_card]
  exact e.symm.trans_lt (Nat.add_lt_add_left T.small _)

noncomputable def order [Finite Ω] : Fin T.count ≃ T.Free := (Finite.equivFin T.Free).symm
end Tree

namespace Factors
variable (d : Factors N t S)

def tag (g : G) (i : Ω) : d.image := ⟨d.label g i,t.loop g i,rfl⟩

def inLabels (D : Subgroup d.image) : Subgroup G where
  carrier := {g | ∀ i : Ω, d.tag g i ∈ D}
  one_mem' := by
    intro i
    rw [show d.tag 1 i = 1 by apply Subtype.ext; simp [tag,label]]
    exact D.one_mem
  mul_mem' {g h} hg hh := by
    intro i
    rw [show d.tag (g*h) i = d.tag g i * d.tag h (g⁻¹ • i) from
      Subtype.ext (d.label_mul g h i)]
    exact D.mul_mem (hg i) (hh _)
  inv_mem' {g} hg := by
    intro i
    have eq := d.label_inv g (g • i)
    rw [inv_smul_smul] at eq
    rw [show d.tag g⁻¹ i = (d.tag g (g • i))⁻¹ from Subtype.ext eq]
    exact D.inv_mem (hg _)

lemma all_labels {D : Subgroup d.image} (h : d.inLabels D = ⊤) : D = ⊤ := by
  apply top_unique
  rintro ⟨_,a,rfl⟩ _
  have h1 : (a:G) ∈ d.inLabels D := h ▸ mem_top _
  have eq : d.tag (a:G) t.pt = ⟨d.phi a,a,rfl⟩ := by
    apply Subtype.ext
    simp [tag,label]
  exact eq ▸ h1 t.pt

variable [Finite Ω] (T : Tree x t)
noncomputable def raw (k : Fin T.count) : d.image :=
  d.tag (x (T.order k).val.1) (T.order k).val.2

theorem raw_generates (hx : span x ⊔ N = ⊤) :
    span (d.raw T) ⊔ d.inside = ⊤ := by
  apply d.all_labels
  apply top_unique
  rw [← hx]
  apply sup_le
  · rw [span_le]
    intro j i
    by_cases h : (j,i) ∈ T.B
    · have e : d.tag (x j) i = 1 := by
        apply Subtype.ext
        change d.phi (t.loop (x j) i) = 1
        rw [T.flat (j,i) h,map_one]
      rw [e]
      exact one_mem _
    · obtain ⟨k,hk⟩ := T.order.surjective ⟨(j,i),h⟩
      have v := mem_span (d.raw T) k
      unfold raw at v
      rw [hk] at v
      exact (show span (d.raw T) ≤ span (d.raw T) ⊔ d.inside from le_sup_left) v
  · intro a ha i
    apply (show d.inside ≤ span (d.raw T) ⊔ d.inside from le_sup_right)
    exact ⟨_,(d.label_inner ⟨a,ha⟩ i).symm⟩

end Factors

end Tame.Lifting
