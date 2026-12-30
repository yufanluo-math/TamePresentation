module
public import Tame.BadLeaf
public import Tame.StateOrthogonal

@[expose] public section

/-! One tuple, one approximating tree, and one common digit width.
Only the leaves meeting the ordinary fee cap still require a construction. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Terminal Real Filter
namespace Tame.Table
open Packet Aux Comparison
noncomputable section

variable [TapeTheory] [OpsTheory] {t : Table} {sp : Spectator} {i j : t.I}
  {f : Mask t.H} (hf : t.Binary i j f)
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  {M : Model (t.script sp)} (T : TensorModel (t.site sp M))
  {P : ℝ} (hP : 0 < P) (C α : ℝ)

def GoodLeaf (M : Model (t.script sp)) (C α : ℝ) : Prop :=
  let u := t.site sp M
  ∀ ρ : ℚ, bill (t.script sp) C ρ u.budget ≤ 21 →
    ∀ d : ℝ, 0 < d → d ≤ scale ρ / 10000 → ∀ q : Nat.Primes, q ≠ t.p →
    Witness (links hf hp hP M d) (Tame.digit M.toFS d q (minusTest (u := u) y))
      (Tame.digit M.toFS d q (u.leaf (tuple u t.g (p.prod y hp) α) ρ))
      (√d/4) (d/100) (d/10^100)

include T in
theorem tree_witness [NeZero N] (hl : 0 < l) (ha : 0 ≤ α)
    (hsmall : α * scaleOf l * (2 * √(s.bStar N)) ≤ 1/1000)
    (happ : T.Approx (bill (t.script sp) C))
    (hgood : GoodLeaf hf hp hP M C α) :
    ∃ d > 0, ∀ᶠ q in cofinite,
      Witness (links hf hp hP M d) (Tame.digit M.toFS d q (minusTest (u := t.site sp M) y))
        (Tame.digit M.toFS d q (center T t.g hp α)) (√d/2) (d*(1/200)) (d/10^100) := by
  let u := t.site sp M
  let A := tuple u t.g (p.prod y hp) α
  obtain ⟨tree,ht,hm⟩ := happ A (1/8) (by norm_num)
  have he : T.phi A = center T t.g hp α := tuple_center T t.g hp α
  rw [he] at ht
  obtain ⟨d,hd,hn⟩ := narrow (leaves tree) (fun ρ => scale ρ / 10000)
    (fun ρ => div_pos (scale_pos ρ) (by norm_num))
  refine ⟨d,hd,tree_to_root M.toFS hd _ _ _ (u.leaf A)
    (fun ρ => bill (t.script sp) C ρ u.budget ≤ 21) tree ht hm ?_⟩
  filter_upwards [eventually_cofinite_ne t.p] with q hq
  intro ρ hρ
  split
  · exact hgood ρ ‹_› d hd (hn ρ hρ) q hq
  · exact fallback hf hp hP q hd _ _ (leaf_pair T t.g hp α hl ha ρ hsmall)
      (fun a σ => leaf_fixed (u := u) t.g hp i j f α a σ ρ)

def GoodLeaves (M : Model (t.script sp)) (C α : ℝ) : Prop :=
  ∃ ξ : ℝ, 0 < ξ ∧ ∃ s : Packet t ξ, ∃ P : ℝ, ∃ hP : 0 < P,
    ∀ᶠ l : ℕ in atTop, ∀ {p : Reg (s.P steps l)} {y : Reg (Positions l)}
      (hp : Disjoint p.bits y.bits) (i j : t.I), i ≠ j →
      ∀ f (hf : t.Binary i j f), GoodLeaf hf hp hP M C α

theorem upper_of_leaves (ha : 0 < α)
    (happ : T.Approx (bill (t.script sp) C)) (hgood : GoodLeaves M C α) :
    UpperFor T α := by
  obtain ⟨ξ,hξ,s,P,hP,hg⟩ := hgood
  apply upper_of_root
  refine ⟨ξ,hξ,s,?_⟩
  filter_upwards [hg,eventually_gt_atTop 0,eventually_small steps s α] with l h hl hs
  intro p y hp i j hij f hf r _
  have : NeZero steps := ⟨by decide⟩
  obtain ⟨d,hd,hq⟩ := tree_witness hf hp T hP C α hl ha.le hs happ (h hp i j hij f hf)
  refine ⟨d,hd,?_⟩
  filter_upwards [hq] with q hw
  exact witness_root hf hp T α r hP q hl hd hw

end
end Tame.Table
