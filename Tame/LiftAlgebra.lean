module
public import Tame.CriticalPrice

@[expose] public section

/-! Two maps of finite intervals. The loss on restricting to a
subobject is charged only on the part outside the next term of
the filtration. This formulation works without transverse intersections. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame.Aux
open Stage Obj
noncomputable section
variable {L : Type*} [RankLat L] {A B E : L}

theorem loss_on_restriction (h : B ≤ A) (h' : B ≤ E) (U : L) :
    gap A E ≤ gap (A ⊓ U) E + (gap A U - gap B U) := by
  have he : (A ⊓ U ⊓ E) ⊓ B = B ⊓ U := by
    rw [inf_assoc _ E B,inf_eq_right.mpr h',inf_assoc,inf_comm U,
      ← inf_assoc,inf_eq_right.mpr h]
  have hl := len_mono (show (A ⊓ U ⊓ E) ⊔ B ≤ A ⊓ E from
    sup_le (inf_le_inf inf_le_left le_rfl) (le_inf h h'))
  have hv := len_val (A ⊓ U ⊓ E) B
  rw [he] at hv
  unfold gap
  linarith only [hl,hv]

variable {H : Stage} [H.Full] {O V W Z : H.Obj}

theorem two_maps (f : O ⟶ₒ V) (g : O ⟶ₒ W) (p : Z ⟶ₒ W)
    {T T' : O.Cut} (U : O.Cut) (E : V.Cut) (E' X : Z.Cut) (ht : T' ≤ T)
    (hn : T' ≤ f.comap E) (hi : g.map (T ⊓ U) ≤ p.map X)
    (hk : T ⊓ g.comap (p.map E') ≤ f.comap E) :
    gap (f.map T) E ≤ gap X E' + (gap T U - gap T' U) := by
  rw [Hom.gap_map]
  refine (loss_on_restriction ht hn U).trans (add_le_add_left ?_ _)
  have hl : T ⊓ U ⊓ g.comap (p.map E') ≤ T ⊓ U ⊓ f.comap E :=
    le_inf inf_le_left ((inf_le_inf inf_le_left le_rfl).trans hk)
  calc
    _ ≤ gap (T ⊓ U) (g.comap (p.map E')) := sub_le_sub_left (len_mono hl) _
    _ = gap (g.map (T ⊓ U)) (p.map E') := (g.gap_map ..).symm
    _ ≤ gap (p.map X) (p.map E') := gap_mono_left hi _
    _ ≤ gap X E' := p.gap_map_le_map ..

end
end Tame.Aux
