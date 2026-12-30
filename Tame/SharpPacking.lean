/- Adapted from OpenAI Math, ShaFiniteness/Edge/Packing.lean, revision
   25d68c071b48, Apache-2.0 (see verification/OPENAI-LICENSE).
   The moment bound charges only the actual per-place alphabet. -/
module
public import Tame.SharpWitness
public import Tame.SharpPurityCollision

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Edge.Stars
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real Ops

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : FixedPacking.Tune} {ι : Type}
  [Fintype ι] [Nonempty ι]

theorem finite_collision (D : Stars T p.par ι)
    {m : ℕ} [NeZero m] (dict : V → Fin m → p.par.Γ)
    (hk : ∀ v i, ∃ a, dict v a = D.code v i)
    (hn : (Nat.card ι : ℝ) ≤ p.P)
    (ho : log m + 1/p.P ≤ p.P ^ 2)
    (hr : exp (log m + 1/p.P) < (1 - FixedPacking.margin p) * (Nat.card ι : ℝ) ^ p.b) :
    ∃ i j : ι, i ≠ j ∧ dist (FixedPacking.mix p (D.ray none) (D.ray (some i)))
      (FixedPacking.mix p (D.ray none) (D.ray (some j))) ≤ 2 / p.P ^ 4 := by
  have hN : log (Nat.card ι) ≤ p.par.P ^ 105 := by
    have h : 0 < (Nat.card ι : ℝ) := by exact_mod_cast Nat.card_pos
    have e : p.P ≤ p.par.P ^ 105 := by money
    linarith [Real.log_le_sub_one_of_pos h]
  obtain ⟨η, hη, fresh⟩ := D.fresh
  let A (I : Set ℕ) := ⋃ j ∈ I, D.bits j
  have mono : Monotone A := fun _ _ h => Set.biUnion_subset_biUnion_left h
  have sub {I} {j} (hj : j ∈ I) : D.bits j ⊆ A I := Set.subset_biUnion_of_mem hj
  have disj {I J} (h : Disjoint I J) : Disjoint (A I) (A J) := by
    simp only [A, Set.disjoint_iUnion_left]
    simp only [Set.disjoint_iUnion_right]
    exact fun _ hi _ hj => D.disj (h.ne_of_mem hi hj)
  let S : BlockSystem s.L := {
    total_eq := s.total_one
    lattice I := T.block.lattice (A I)
    mono := T.block.mono.comp mono
    indep h := T.block.indep (disj h)
  }
  let inp : FixedPacking.Input p ι s.L := {
    S := S
    overhead := log m + 1/p.P
    overhead_le := ho
    reserve := hr
    count_le := hn
    probe := D.probe
    centered l := mesh_len p.par s.normalized _
    bounded := D.cap
    step l := mesh_simple p.par _
    radius := D.probe_radius
    copy j := s.meter.action (D.copy j)
    copy_on j l := (D.probe_on j l).mono (sub (Set.mem_singleton j))
    adm B k X := B ≤ p.P ^ 2000 ∧ Nonempty (D.Cluster B (A (Set.Iio k)) X)
    eta := η
    eta_pos := hη
    empty := ⟨pow_nonneg p.P_pos.le _, D.empty _⟩
    extend {B k X j a} h hj ha ha' h' := by
      obtain ⟨C⟩ := h.2
      obtain ⟨C'⟩ := fresh j ha ha'
      have dis : Disjoint (Set.Iio k) ({j} : Set ℕ) := by simpa
      exact ⟨h', C.add C' ((disj dis).mono_right (sub (Set.mem_singleton j)))
        (mono (Set.Iio_subset_Iio (by omega))) (sub (Nat.lt_succ_self j))⟩
    data h := by
      obtain ⟨C⟩ := h.2
      exact ⟨C.nn, C.supp, C.cap, C.narrow_witness dict hk hN h.1⟩
  }
  obtain ⟨i,j,hij,h⟩ := inp.collision
  have aux (i : ι) : dist (FixedPacking.mix p (D.ray none) (D.ray (some i)))
      (inp.blendFlag i) ≤ δ p.par := by
    unfold FixedPacking.Input.blendFlag FixedPacking.mix
    refine (dist_cadd_le ..).trans ?_
    rw [dist_dil (FixedPacking.ρ_pos p).le, dist_dil (FixedPacking.θ_pos p).le]
    refine (add_le_add (mul_le_mul_of_nonneg_left (D.dist_probe (some i)) (FixedPacking.ρ_pos p).le)
      (mul_le_mul_of_nonneg_left (D.dist_probe none) (FixedPacking.θ_pos p).le)).trans_eq ?_
    rw [← add_mul, FixedPacking.ρ_add_θ, one_mul]
  refine ⟨i,j,hij,(dist_triangle4 _ (inp.blendFlag i) (inp.blendFlag j) _).trans
    ((add_le_add (add_le_add (aux i) h)
      ((dist_comm ..).trans_le (aux j))).trans ?_)⟩
  money

end OAI.NumberTheory.ShaFiniteness.Edge.Stars

