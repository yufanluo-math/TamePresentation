module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.First
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Reciprocity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.GChar.LocalNorm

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

lemma coprime_cancel {G : Type*} [Group G] {x : G} {m n : ℕ}
    (co : Nat.Coprime m n) (a : x^m = 1) (b : x^n = 1) : x = 1 := by
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes co
    (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one b))

lemma local_limit {F : Type} [NormedField F] (q : ℕ) (hq : ‖(q : F)‖ < 1) :
    ∀ᶠ x : Fˣ in 𝓝 1, Tendsto (fun i : ℕ => x^(q^i)) atTop (𝓝 1) := by
  obtain ⟨c,hc,cl⟩ := exists_between hq
  have cp : 0 < c := (norm_nonneg _).trans_lt hc
  let g (x : F) := ∑ i ∈ Finset.range q, x^i
  have cg : Continuous g := continuous_finsetSum _ fun i _ => continuous_id.pow _
  have op : ∀ᶠ y in 𝓝 (1:F), ‖g y‖ < c :=
    (cg.norm.tendsto 1).eventually (gt_mem_nhds (by simpa [g] using hc))
  obtain ⟨ε,ep,he⟩ := Metric.eventually_nhds_iff.mp op
  filter_upwards [Units.continuous_val.tendsto (1:Fˣ) (Metric.ball_mem_nhds (1:F) ep)]
    with x (hx : dist (x:F) 1 < ε)
  let a (i : ℕ) := (x:F)^(q^i)
  have bd (i : ℕ) : dist (a i) 1 ≤ c^i * dist (x:F) 1 := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have b : dist (a i) 1 < ε :=
        (ih.trans (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ cp.le cl.le))).trans_lt hx
      rw [show a (i+1) = a i ^ q by simp only [a,pow_succ q,pow_mul],dist_eq_norm,
        ← geom_sum_mul, norm_mul, pow_succ',mul_assoc]
      exact mul_le_mul (he b).le (by rwa [dist_eq_norm] at ih) (norm_nonneg _) cp.le
  apply (Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff).mpr
  simp only [Function.comp_def,Units.val_pow_eq_pow_val, Units.val_one]
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) bd
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one cp.le cl).mul_const (dist (x:F) 1))

lemma local_limit_at (v : FPlace K) :
    ∀ᶠ x : v.Completionˣ in 𝓝 1, Tendsto (fun i : ℕ => x^(v.p.val^i)) atTop (𝓝 1) := by
  apply local_limit
  rw [← map_natCast (algebraMap ℚ_[v.p] v.Completion),norm_algebraMap',Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.prop.one_lt)

#print axioms local_limit_at

/-- The conductor at a fixed set of places can be bounded uniformly when
the order of the character is prime to the residue characteristics. -/
structure Away (S : Finset Nat.Primes) (m : GChar K) : Prop where
  odd : m.order.Coprime 2
  inside : ∀ v : FPlace K, v.p ∈ S → m.order.Coprime v.p.val
  outside : ∀ v : FPlace K, v.p ∉ S → m.unr v

namespace Away
variable {S : Finset Nat.Primes} {m : GChar K}

lemma local_dvd (m : GChar K) (v : Place K) : (m.atV v).order ∣ m.order := by
  apply Subgroup.card_dvd_of_le
  rintro _ ⟨σ,rfl⟩
  exact ⟨v.loc σ,rfl⟩

lemma arch (h : Away S m) (v : IPlace K) : m.N (.infinite v) = ⊤ := by
  let t : GChar v.Completion := m.atV (.infinite v)
  by_cases ht : t.χ v.localConj = 1
  · exact (GChar.arch_trivial v t ht).2
  have d : t.order ∣ m.order := local_dvd m (.infinite v)
  rw [(GChar.arch_nontrivial v t ht).1] at d
  exact absurd (Nat.eq_one_of_dvd_coprimes h.odd d dvd_rfl) (by decide)

lemma principal (h : Away S m) (v : FPlace K) (hv : v.p ∈ S) (x : v.Completionˣ)
    (hl : Tendsto (fun i : ℕ => x^(v.p.val^i)) atTop (𝓝 1)) : x ∈ m.N (.finite v) := by
  let H : Subgroup v.Completionˣ := m.N (.finite v)
  obtain ⟨i,hi⟩ := (hl.eventually ((m.N_open (.finite v)).eventually_mem H.one_mem)).exists
  have hx := (m.atV (.finite v)).pow_norm x
  apply (QuotientGroup.eq_one_iff (N := H) x).mp
  apply coprime_cancel (((h.inside v hv).of_dvd_left (local_dvd m (.finite v))).pow_right i)
  · rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hx
  · rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hi

end Away
#print axioms Away.principal

end Harbater.Relations
