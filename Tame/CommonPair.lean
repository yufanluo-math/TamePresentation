module
public import Tame.ColumnAction
public import Tame.PacketColumns

@[expose] public section

/-! Deduction of a common pair from the geometric column assertion,
then of the symbol gain for every choice of the binary mask. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real Equiv

namespace Tame
open Switch Column

noncomputable section
variable {V F : Type} [Fintype V] {w : V → ℝ} [FlagTheory.{1}]
  {u : Ops.Site w F} (T : TensorModel u)

/-- Target of exact coincidence for the readings used here. -/
def Coincidence : Prop :=
  ∀ {P A Z G I : Type} [Group G] [Finite I] {m : ℕ} (p : Reg P) (z : Reg Z)
    (h : Disjoint p.bits z.bits) (x : V → P → A) (e : G →* Perm Z) (b : I → P → G),
    1 < m → m < Nat.card I → 1 < Nat.card Z →
    (∀ v, Balanced (fun i => x v (p i))) →
    (∀ v, Nat.card (Set.range (fun i => u.meter.read (extend (p.prod z h) e (x v) (b i)))) ≤ m) →
    let a := 1 - log m / log (Nat.card I)
    ∃ i j, i ≠ j ∧
      cadd (dil (1-a) (mean T p x)) (dil a (endpoint T (x := x) h e (b i))) =
        cadd (dil (1-a) (mean T p x)) (dil a (endpoint T (x := x) h e (b j)))

namespace Table.Packet
open Tame.Dyadic
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  (g : V → t.Γ) (p : Reg (s.P N l))

def Gain (i j : t.I) (f : Mask t.H) : Prop :=
  (1-t.θ) * log (Nat.card (Joint N l)) ≤
    pair (cadd (u.meter.read (fun k => pads i j f s.code (p k)))
      (mean T p (fun v => s.old (g v)))) (u.meter.read (fun k => symbols i (p k)))

theorem common_pair (hc : Coincidence T) (hg : ∀ v, Nat.card (Set.range (g v)) ≤ t.m) :
    ∃ i j : t.I, i ≠ j ∧ ∀ f, Gain T g p i j f := by
  classical
  obtain ⟨k,z,e,hz,he,hev,hn⟩ := Column.fresh (Columns t N l) N l p.bits
  let Z := Joint N l × Positions k
  have : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.mp ((by decide : 1 < 8).trans_le hn)
  have hx := fun v => old_balanced (s := s) (g v) p.balanced
  obtain ⟨i,j,hij,hcol⟩ := hc p z hz (fun v => s.old (g v)) e s.column t.hm t.hn
    ((by decide : 1 < 8).trans_le hn) hx (fun v => local_width u.meter hz e _ (hg v))
  have h1 : 0 ≤ 1 - t.θ := sub_nonneg.mpr t.theta_mem.2.le
  have h2 : 1 - t.θ ≤ 1 := sub_le_self _ t.theta_mem.1.le
  have hf := from_coincidence T hz hx e (s.column i) (s.column j) h1 h2 hcol
  refine ⟨i,j,hij,fun f => ?_⟩
  have hs := symbols_balanced (s := s) i j f p.balanced
  have : Finite (s.P N l) := p.balanced.finite
  exact prefix_gain T hz hx ((by decide : 5 ≤ 8).trans hn) hev
    (pads i j f s.code) (ratios i j) keyLetters (symbols i) hs.fst hs.snd
    (fun _ _ _ h => key_of_old h)
    (fun _ _ h r k => symbols_recover i j f s.code h r k) h1 h2 ⟨e,he⟩ hf

end Table.Packet
end
end Tame
