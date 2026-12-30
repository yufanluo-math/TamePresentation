module
public import Tame.Packet
public import Tame.SymbolGate
public import OAI.NumberTheory.ShaFiniteness.Flags.Balanced

@[expose] public section

/-! Realizing the arrays and the shared position in the OpenAI bit tape. -/
open OAI.NumberTheory.ShaFiniteness

namespace Tame

abbrev Positions (l : ℕ) := Fin l → Bit

theorem positions_card (l : ℕ) : Nat.card (Positions l) = 2^l := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

namespace Table.Packet
open Tame.Array Tame.Dyadic
noncomputable section
variable {t : Table} {ξ : ℝ} (s : Packet t ξ)

abbrev P (N l : ℕ) := t.Premise s.d s.k s.Out (Fin N) (Positions l)
abbrev U (N l : ℕ) := t.Roll s.d s.k s.Out (Fin N) (Positions l)

theorem body_size (N l : ℕ) : ∃ m : ℕ, Nat.card (s.P N l) = 2^m := by
  unfold P Premise Body
  rw [Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fun, s.letter_size,
    s.out_size, positions_card, ← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
  exact ⟨_, rfl⟩

theorem input_size (N l : ℕ) : ∃ m : ℕ, Nat.card (s.U N l) = 2^m := by
  obtain ⟨m,hm⟩ := s.body_size N l
  refine ⟨m+l, ?_⟩
  change Nat.card (s.P N l × Positions l) = _
  rw [Nat.card_prod, hm, positions_card, pow_add]

theorem separate_registers (N l : ℕ) (I : Finset ℕ) :
    ∃ (r : Reg (s.P N l)) (y : Reg (Positions l)),
      Disjoint r.bits y.bits ∧ Disjoint (r.bits ∪ y.bits) I := by
  obtain ⟨m,hm⟩ := s.body_size N l
  obtain ⟨r,hr⟩ := Reg.exists_disjoint hm I
  obtain ⟨y,hy⟩ := Reg.exists_disjoint (positions_card l) (r.bits ∪ I)
  rw [Finset.disjoint_union_right] at hy
  exact ⟨r, y, hy.1.symm, Finset.disjoint_union_left.mpr ⟨hr,hy.2⟩⟩

variable {s} {N l : ℕ}

def old (s : Packet t ξ) (g : t.Γ) (x : s.P N l) := before (s.readOut g) x
def fresh (s : Packet t ξ) (g : t.Γ) (x : s.U N l) := after (s.readOut g) x
def aux (s : Packet t ξ) (g c : t.Γ) (x : s.P N l) := extra (s.coords g c) x

theorem old_pair {g c : t.Γ} (hc : c ∈ entryPartition g)
    {x : TapeBits → s.P N l} (hx : Balanced x) :
    Balanced (fun w => (s.old g (x w), s.aux g c (x w))) := by
  have he : (fun z => (s.coords g c z).1) = s.readOut g := funext (s.coords_fst hc)
  have h := hx.equiv (bodyCoords (s.coords g c))
  change Balanced (fun w => (before (fun z => (s.coords g c z).1) (x w),
    extra (s.coords g c) (x w))) at h
  rw [he] at h
  exact h

theorem fresh_pair {g c : t.Γ} (hc : c ∈ entryPartition g)
    {x : TapeBits → s.U N l} (hx : Balanced x) :
    Balanced (fun w => (s.fresh g (x w), s.aux g c (x w).1)) := by
  have he : (fun z => (s.coords g c z).1) = s.readOut g := funext (s.coords_fst hc)
  have h := hx.equiv (fullCoords (s.coords g c))
  change Balanced (fun w => (after (fun z => (s.coords g c z).1) (x w),
    extra (s.coords g c) (x w).1)) at h
  rw [he] at h
  exact h

theorem old_balanced (g : t.Γ) {x : TapeBits → s.P N l} (hx : Balanced x) :
    Balanced (fun w => s.old g (x w)) :=
  (old_pair (g := g) (entryPartition g).one_mem hx).fst

theorem fresh_balanced (g : t.Γ) {x : TapeBits → s.U N l} (hx : Balanced x) :
    Balanced (fun w => s.fresh g (x w)) :=
  (fresh_pair (g := g) (entryPartition g).one_mem hx).fst

theorem symbols_balanced (i j : t.I) (f : Mask t.H)
    {x : TapeBits → s.P N l} (hx : Balanced x) :
    Balanced (fun w => (pads i j f s.code (x w), symbols i (x w))) :=
  (hx.equiv (symbolCoords i j f s.code)).fst

end
end Table.Packet
end Tame
