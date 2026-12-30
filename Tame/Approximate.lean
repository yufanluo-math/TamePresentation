module
public import Tame.Transport
public import OAI.NumberTheory.ShaFiniteness.Flags.Rare

@[expose] public section

/-! A single extra register realizes the rounded joint table. -/

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Rounding

variable {Ω A B Z X : Type*}

def Near (r : TapeBits → A) (z : TapeBits → Z) (ε : ℝ) : Prop :=
  ∃ r' : TapeBits → A, Balanced r' ∧ (∀ u v, z u = z v → r' u = r' v) ∧
    prob (fun w => r w ≠ r' w) ≤ ε

theorem near_le [Flags X] {m : Meter X} (ht : m.Tensor)
    {r : TapeBits → A} {z : TapeBits → Z} {ε : ℝ} (hr : Balanced r)
    (hz : Balanced z) (h : Near r z ε) :
    dist (m.read r) (m.read z) ≤
    100 * √(rate X) * log (Nat.card A) * √√ε +
    √(rate X * (log (Nat.card Z) - log (Nat.card A))) := by
  obtain ⟨s,hs,hf,hp⟩ := h
  apply (dist_triangle _ (m.read s) _).trans
  apply add_le_add (ht.dist_read_le hr hs hp)
  rw [dist_comm, ← m.dist_read_sq hz hs hf, Real.sqrt_sq dist_nonneg]

theorem bad_fraction {a b d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (h : a + b * d ≤ k * d) :
    (a : ℝ) / ↑(d*k) ≤ 1 - (b : ℝ) / k := by
  have hh : (a : ℝ) + b * d ≤ k * (d : ℝ) := by exact_mod_cast h
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Nat.cast_mul]
  field_simp
  linarith

theorem rounded [Finite Ω] [Nonempty Ω] [Finite A] [Finite B] (r : Reg Ω)
    {x : Ω → A} {y : Ω → B} (hx : Uniform x) (hy : Uniform y) (k : ℕ)
    (ha : Nat.card A ∣ 2^k) (hb : Nat.card B ∣ 2^k)
    {ε : ℝ} (hε : 1 - Nat.card (Good (joint x y) (2^k)) / ((2^k : ℕ) : ℝ) ≤ ε) :
    ∃ z : TapeBits → Fin (2^k), Balanced z ∧
      Near (fun w => x (r w)) z ε ∧ Near (fun w => y (r w)) z ε := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  obtain ⟨e,a,b,hb⟩ := transport hx hy hm.symm hn.symm
  obtain ⟨s,hs⟩ := Reg.exists_disjoint (Nat.card_fin (2^k)) r.bits
  let u := r.prod s hs.symm
  let z : TapeBits → Fin (2^k) := fun w => (e (u w)).1
  have hz : Balanced z := (u.balanced.equiv e).fst
  let bad (p : Ω × Fin (2^k)) :=
    (x p.1,y p.1) ≠ ((a (e p).1).1,(b (e p).1).1)
  have h : prob (fun w => bad (u w)) ≤ ε := by
    rw [u.balanced.prob_eq_frac bad, frac, Nat.card_prod, Nat.card_fin]
    exact (bad_fraction Nat.card_pos (by positivity) hb).trans hε
  refine ⟨z,hz,⟨fun w => (a (z w)).1, (hz.equiv a).fst, fun _ _ h => congrArg (fun z => (a z).1) h, ?_⟩,
    ⟨fun w => (b (z w)).1, (hz.equiv b).fst, fun _ _ h => congrArg (fun z => (b z).1) h, ?_⟩⟩
  · exact (prob_mono fun w hex he => hex (Prod.mk.inj he).1).trans h
  · exact (prob_mono fun w hex he => hex (Prod.mk.inj he).2).trans h

end Tame.Rounding
