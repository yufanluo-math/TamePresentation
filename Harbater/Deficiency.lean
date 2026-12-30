module
public import Harbater.LowerRelations
public import Harbater.RayBound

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
open Multiplicative

lemma char_vanish {S : Finset Nat.Primes} (m : GChar K) {p : ℕ} (hp : p.Prime)
    (big : (commonNorm K S).index < p) (odd : 2 < p) (av : ∀ q ∈ S, q.val < p)
    (un : ∀ v : FPlace K, v.p ∉ S → m.unr v)
    (hd : m.order ∣ p) (σ : GalAbs K) : m.χ σ = 1 := by
  have co (e : ℕ) (h : 0 < e) (l : e < p) : m.order.Coprime e :=
    (hp.coprime_iff_not_dvd.mpr fun d => l.not_ge (Nat.le_of_dvd h d)).of_dvd_left hd
  have hm : Away S m := ⟨co 2 (by decide) odd,fun v hv => co _ v.p.prop.pos (av v.p hv),un⟩
  have h : m.order = 1 := (hp.eq_one_or_self_of_dvd _ hd).resolve_right
    ((ray_bound K S m hm).trans_lt big).ne
  simpa [h] using m.pow_order σ

lemma avoid_prime (S : Finset Nat.Primes) (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 2 < p ∧ ∀ q ∈ S, q.val < p := by
  obtain ⟨p,h,hp⟩ := Nat.exists_infinite_primes (n + 3 + S.sup Subtype.val)
  refine ⟨p,hp,by omega,by omega,fun q hq => ?_⟩
  have : q.val ≤ S.sup Subtype.val := Finset.le_sup (f := Subtype.val) hq
  omega

theorem nonnegative {G : Type} [Group G] [TopologicalSpace G] [T2Space G] {d r : ℕ}
    (S : Finset Nat.Primes) (prj : GalAbs K →* G) (hc : Continuous prj) (hs : Surjective prj)
    (un : ∀ v : FPlace K, v.p ∉ S → v.inertia ≤ prj.ker) (h : Presents G d r) : d ≤ r := by
  obtain ⟨p,hp,b,o,av⟩ := avoid_prime S (commonNorm K S).index
  let y : QZ := ofAdd ((1/(p:ℚ) : ℚ) : AddCircle (1 : ℚ))
  let C := zpowers y
  have card : Nat.card C = p :=
    (Nat.card_zpowers y).trans (AddCircle.addOrderOf_period_div hp.pos)
  have : Finite C := Nat.finite_of_card_ne_zero (card.symm ▸ hp.ne_zero)
  have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (card.symm ▸ hp.one_lt)
  refine relation_lower h C ?_
  intro f hf x
  let χ := C.subtype.comp (f.comp prj)
  have ker : χ.ker = (f.comp prj).ker := by
    ext σ
    exact (Subtype.val_injective.eq_iff' (map_one C.subtype))
  let m : GChar K := ⟨χ,by rw [ker];exact hf.preimage hc⟩
  have hd : m.order ∣ p := by
    rw [← card]
    apply Subgroup.card_dvd_of_le
    rintro _ ⟨σ,rfl⟩
    exact (f (prj σ)).prop
  have ur (v : FPlace K) (hv : v.p ∉ S) : m.unr v := by
    change v.inertia ≤ χ.ker
    rw [ker]
    intro σ hσ
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (un v hv hσ),map_one]
  obtain ⟨σ,rfl⟩ := hs x
  exact Subtype.ext (char_vanish m hp b o av ur hd σ)

#print axioms nonnegative

end Harbater.Relations
