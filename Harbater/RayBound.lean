module
public import Harbater.SmallUnits

@[expose] public noncomputable section
namespace Harbater.Relations
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function Subgroup Filter Topology
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.CFT
open scoped LocalNorm PlaceNorm
variable {K : Type} [Field K] [NumberField K] [Places K]
open RestrictedProduct

def commonNorm (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) :
    Subgroup (Classes K) := ⨅ (m : GChar K) (_ : Away S m), m.classNorm

variable (K) (S : Finset Nat.Primes)

lemma commonNorm_open : IsOpen (commonNorm K S : Set (Classes K)) := by
  let B (v : Place K) : Set v.Completionˣ := {x | ∀ m : GChar K, Away S m → x ∈ m.N v}
  have hb (v) : B v ∈ 𝓝 1 := by
    cases v with
    | infinite v =>
      exact Filter.univ_mem' (fun x m h => (h.arch v).ge (mem_top x))
    | finite v =>
      by_cases hv : v.p ∈ S
      · exact (local_limit_at v).mono fun x hx m h => h.principal v hv x hx
      · exact mem_of_superset ((U_open (.finite v)).mem_nhds (U _).one_mem)
          fun _ hx m h => m.U_le_N (h.outside v hv) hx
  have he : ∀ᶠ v in cofinite, (U v : Set v.Completionˣ) ⊆ B v := by
    apply Place.eventually_cofinite_iff.mpr
    filter_upwards [FPlace.tendsto_p.eventually (show ∀ᶠ p in cofinite, p ∉ S from
      S.finite_toSet.compl_mem_cofinite)] with v hv x hx m h
    exact m.U_le_N (h.outside v hv) hx
  have ho : RP.box B ∈ 𝓝 (1 : Ide K) := RP.box_nhds U_open hb he
  have hn : q '' (RP.box B : Set (Ide K)) ∈ 𝓝 1 := by
    simpa using open_q.isOpenMap.image_mem_nhds ho
  apply Subgroup.isOpen_of_mem_nhds
  apply mem_of_superset hn
  rintro _ ⟨x,hx,rfl⟩
  exact mem_iInf.mpr fun m => mem_iInf.mpr fun h => ⟨x,fun v => hx v m h,rfl⟩

lemma commonNorm_index : (commonNorm K S).FiniteIndex := by
  let w : IPlace K := Classical.arbitrary _
  let x : w.Completionˣ := Units.mk0 (algebraMap ℝ _ (Real.exp 1))
    ((map_ne_zero _).mpr (Real.exp_pos _).ne')
  let a : Classes K := q (CFT.inject (.infinite w) x)
  have ha : 0 < logSize a := by
    unfold a
    rw [logSize,modulus_inject]
    change 0 < Real.log (‖(x : w.Completion)‖ ^ w.localDegree)
    rw [Real.log_pow]
    dsimp [x]
    rw [norm_algebraMap',Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp,mul_one]
    exact_mod_cast w.localDegree_pos
  let H := commonNorm K S
  have ha' : a ∈ H := by
    refine mem_iInf.mpr fun m => mem_iInf.mpr fun h => m.inject_N _ ?_
    rw [h.arch]
    trivial
  have := QuotientGroup.discreteTopology_iff.mpr (commonNorm_open K S)
  constructor
  apply Subgroup.index_ne_zero_iff_finite.mpr
  rw [← Set.finite_univ_iff]
  refine ((compact_slab (K:=K) 0 (logSize a)).image
    (QuotientGroup.continuous_mk (N := H))).finite_of_discrete.subset ?_
  rintro ⟨y⟩ -
  obtain ⟨z,hz⟩ := into_slab ha y
  refine ⟨_,hz,?_⟩
  apply QuotientGroup.eq.mpr
  exact (show (y / a^z)⁻¹ * y = a^z from inv_mul_eq_iff_eq_mul.mpr
    (div_mul_cancel _ _).symm).symm ▸ H.zpow_mem ha' z

theorem ray_bound (m : GChar K) (h : Away S m) : m.order ≤ (commonNorm K S).index := by
  have := commonNorm_index K S
  exact m.first.trans (Subgroup.index_antitone (iInf₂_le m h))

#print axioms ray_bound

end Harbater.Relations
