module
public import Harbater.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import Harbater.Silent

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1800000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : CRep R G}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {φ : H →ₜ* G}
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {l : D →ₜ* H} {B : Subgroup D}
variable {p ℓ : Nat.Primes} {a : H → M}
omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma Relative.pow (h : Relative φ M a) {x : H} (hx : φ x = 1) (j : ℕ) :
    a (x^j) - a 1 = j • (a x - a 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',h.mul hx,add_sub_right_comm,ih,add_nsmul,one_nsmul]

omit [IsTopologicalGroup G] in
lemma wild_silent [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
    [DiscreteTopology M] (co : ℓ ≠ p) (hk : KilledBy p.val M) (ca : Continuous a)
    (h : Relative φ M a) (kill : (wild ℓ B).map l.toMonoidHom ≤ φ.ker) :
    (wild ℓ B).map l.toMonoidHom ≤ silent a := by
  rw [Subgroup.map_le_iff_le_comap]
  apply wild_mono inferInstance ((silent_closed ca).preimage l.continuous)
  intro x hx tx
  have hw : x ∈ wild ℓ B :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨hx,tx⟩)
  have hφ : φ (l x) = 1 := kill (Subgroup.mem_map_of_mem _ hw)
  apply h.invisible hφ
  obtain ⟨U,hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((isOpen_discrete {a 1}).preimage (ca.comp l.continuous))
    (show a (l 1) = a 1 by rw [map_one])
  obtain ⟨j,hj⟩ := tx U
  have t : a (l (x^(ℓ.val^j))) = a 1 := hu hj
  rw [map_pow] at t
  have e := h.pow hφ (ℓ.val^j)
  rw [t,sub_self] at e
  have cop := ((Nat.coprime_primes ℓ.prop p.prop).mpr (fun h => co (Subtype.ext h))).pow_left j
  have k : Multiplicative.ofAdd (a (l x) - a 1) = 1 := by
    apply coprime_cancel cop
    · rw [← ofAdd_nsmul, ← e]; rfl
    · rw [← ofAdd_nsmul, hk]; rfl
  exact sub_eq_zero.mp (congrArg Multiplicative.toAdd k)

#print axioms wild_silent

end Harbater.Relations
