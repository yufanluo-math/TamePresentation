/- Adapted from OpenAI Math, ShaFiniteness/Edge/Packing.lean, revision
   25d68c071b48, Apache-2.0 (see verification/OPENAI-LICENSE).
   The moment bound charges only the actual per-place alphabet. -/
module
public import OAI.NumberTheory.ShaFiniteness.Edge.Cluster

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real Ops

namespace Stars

private lemma narrow_allowance {p : Param} {N M B : ℝ} (hM : 0 ≤ M) (hN : N ≤ p.P ^ 105)
    (hB : 0 ≤ B) (hB' : B ≤ p.P ^ 2000) :
    δ p*B + (B/(2*θ p) + θ p*M) + (δ p*B + δ p*N) ≤ B/2 + (M + 1/p.P) := by
  have hd := δ_pos p
  have ht := θ_pos p
  have ht' : θ p ≤ 1 := by unfold θ; linarith
  have h : B/(2*θ p) ≤ B/2 + 2*δ p*B := by
    rw [div_le_iff₀ (by positivity)]
    have k := mul_nonneg (sub_nonneg.mpr (θ_half p)) (mul_nonneg hd.le hB)
    unfold θ at *
    linarith
  have i : θ p * M ≤ M := mul_le_of_le_one_left hM ht'
  have m := mul_le_mul_of_nonneg_left hN hd.le
  have b := mul_le_mul_of_nonneg_left hB' hd.le
  have : 4 * (δ p * p.P^2000) + δ p * p.P ^ 105 ≤ 1/p.P := by money
  linarith

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {ι : Type}

variable [Fintype ι] [Nonempty ι]

lemma Cluster.narrow_witness {D : Stars T p ι} {B A X} (C : D.Cluster B A X)
    {m : ℕ} [NeZero m] (k : V → Fin m → p.Γ)
    (hk : ∀ v i, ∃ a, k v a = D.code v i)
    (hN : log (Nat.card ι) ≤ p.P ^ 105) (hB : B ≤ p.P ^ 2000) :
    ∃ J, (∀ i, X (some i) ≤ J) ∧ Capped J ∧
      (∫ t, exp t ∂displ (X none) J) ≤ exp (B/2 + (log m + 1/p.P)) := by
  let J := Finset.univ.sup' Finset.univ_nonempty (fun i => X (some i))
  refine ⟨J, (fun i => Finset.le_sup' (fun j => X (some j)) (Finset.mem_univ i)),
    Finset.sup'_induction _ _ (fun _ ha _ hb => ha.sup hb) (fun i _ => C.cap (some i)), ?_⟩
  let y (v) := Finset.univ.sup' Finset.univ_nonempty (fun a => C.x v (some (k v a)))
  have h : Bnd (star T D.code C.x none) (T.phi y) (θ p) (B/(2*θ p) + θ p*log m) :=
    Bnd.phi T (θ_pos p) (fun v => by
      simpa only [Nat.card_fin] using! Bnd.union (fun a => C.diff v (k v a)))
  have u : Bnd (T.phi y) J (δ p) (δ p*B + δ p*log (Nat.card ι)) :=
    Bnd.union (fun i => (C.upper (some i)).mono_left (T.law.mono fun v => by
      obtain ⟨a,ha⟩ := hk v i
      change C.x v (some (D.code v i)) ≤ _
      rw [← ha]
      exact Finset.le_sup' (fun c => C.x v (some (k v c))) (Finset.mem_univ a)))
  have m := (((C.lower none).trans h).trans u).weaken (narrow_allowance
    (log_nonneg (by exact_mod_cast (NeZero.pos m))) hN C.nn hB)
  rw [show δ p + θ p + δ p = 1 by unfold θ; ring] at m
  simpa using m.moment.bound


end Stars
end OAI.NumberTheory.ShaFiniteness.Edge
