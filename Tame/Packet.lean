module
public import Tame.Template

@[expose] public section

/-! Single-position data, chosen before the pair of columns or the
number of positions per array. -/

namespace Tame.Table
open Tame.Dyadic
noncomputable section

structure Packet (t : Table) (ξ : ℝ) where
  d : Shape
  m : ℕ
  k : ℕ
  adequate : Adequate t.Γ d m ξ
  code : t.Raw ↪ Pad k
  large : Nat.card t.Λ ^ 2 + 1 < 2^k

theorem packet_exists (t : Table) {ξ : ℝ} (hξ : 0 < ξ) : Nonempty (Packet t ξ) := by
  obtain ⟨d,m,h⟩ := adequate_exists t.Γ hξ
  obtain ⟨k,⟨e⟩,hk⟩ := t.code_exists
  exact ⟨⟨d,m,k,h,e,hk⟩⟩

namespace Packet
variable {t : Table} {ξ : ℝ} (s : Packet t ξ)

abbrev Letter := t.X s.d s.k
abbrev Out := Pad (s.m + (s.k + 1))
abbrev Slot := Index t.Γ s.d

theorem label_size : Nat.card (t.B s.d s.k) = 2 ^ (s.m + (s.k + 1)) := by
  rw [Nat.card_prod, Nat.card_prod, s.adequate.1, Nat.card_zmod, Nat.card_zmod, pow_add, pow_succ]

theorem slot_size : Nat.card s.Slot = 2 ^ s.m := s.adequate.2.1

theorem out_size : Nat.card s.Out = 2 ^ (s.m + (s.k + 1)) := Nat.card_zmod _

def labelEquiv : t.B s.d s.k ≃ s.Out := by
  letI := Fintype.ofFinite (t.B s.d s.k)
  letI := Fintype.ofFinite s.Out
  exact Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    s.label_size, s.out_size])

def readOut (g : t.Γ) (x : s.Letter) : s.Out := s.labelEquiv (q g x)

def coords (g c : t.Γ) : s.Letter ≃ s.Out × s.Slot :=
  (coordinates g c).trans (s.labelEquiv.prodCongr (Equiv.refl _))

theorem letter_size : Nat.card s.Letter = 2 ^ (s.m + (s.k + 1) + s.m) := by
  rw [Nat.card_congr (s.coords 1 1), Nat.card_prod, s.out_size, s.slot_size, ← pow_add]

instance : Nonempty s.Letter :=
  (Nat.card_pos_iff.mp (by rw [s.letter_size]; positivity)).1

instance : Nonempty s.Slot :=
  (Nat.card_pos_iff.mp (by rw [s.slot_size]; positivity)).1

theorem coords_fst {g c : t.Γ} (hc : c ∈ entryPartition g) (x : s.Letter) :
    (s.coords g c x).1 = s.readOut g x :=
  congrArg s.labelEquiv (coordinates_fst hc x)

theorem preserves {g c : t.Γ} (hc : c ∈ entryPartition g) (l : Clock t.Γ) (x : s.Letter) :
    s.readOut g (act c l x) = s.readOut g x :=
  congrArg s.labelEquiv (q_act hc l x)

theorem relabel_read {g c g' c' : t.Γ} (hc : c ∈ entryPartition g)
    (hc' : c' ∈ entryPartition g') (x : s.Letter) :
    s.readOut g' (relabel g c g' c' x) = s.readOut g x :=
  congrArg s.labelEquiv (relabel_q hc hc' x)

theorem relabel_index (g c g' c' : t.Γ) (x : s.Letter) :
    s.coords g' c' (relabel g c g' c' x) = s.coords g c x :=
  congrArg (s.labelEquiv.prodCongr (Equiv.refl _)) (relabel_coords g c g' c' x)

end Packet
end
end Tame.Table
