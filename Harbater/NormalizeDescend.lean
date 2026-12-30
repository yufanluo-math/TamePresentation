module
public import Harbater.NormalizeLeft
public import Harbater.UnramifiedFixed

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
local notation "Γ" => Multiplicative ZHat
variable {d : G →ₜ* Γ} {j : Γ →ₜ* G}

variable [Finite M] [DiscreteTopology M]

lemma last_normalization (split : ∀ t, d (j t) = t) (u : Two M)
    (r : ∀ x i, i ∈ d.ker → u.val x i = 0) (l : ∀ i ∈ d.ker, ∀ y, u.val i y = 0) :
    ∃ b : G → M, Continuous b ∧ (∀ i ∈ d.ker, b i = b 1) ∧
      ∀ x y, diff M b x y = u.val x y := by
  have right (x y i : G) (hi : i ∈ d.ker) : u.val (x*i) y = u.val x y := by
    rw [mixed u r _ _ _ hi,l _ hi,map_zero,zero_add]
  have valfixed (x y : G) : u.val x y ∈ fixed M d := by
    intro i hi
    have h : x⁻¹*i*x ∈ d.ker := by
      change d i = 1 at hi
      change d _ = 1
      rw [map_mul,map_mul,map_inv,hi,mul_one,inv_mul_cancel]
    have e := u.cycle i x y
    rw [l _ hi,l _ hi,sub_zero,add_zero,sub_eq_zero,show i*x = x*(x⁻¹*i*x) by group,
      right _ _ _ h] at e
    exact e
  have eqv (x y : G) : u.val (j (d x)) (j (d y)) = u.val x y := by
    have h (g : G) : g⁻¹*j (d g) ∈ d.ker := by
      change d _ = 1
      rw [map_mul,map_inv,split,inv_mul_cancel]
    rw [← right x y _ (h x),← right_constant u r _ y _ (h y),
      mul_inv_cancel_left,mul_inv_cancel_left]
  let A := residue M d j
  let : Finite A := inferInstanceAs (Finite ↥(fixed M d))
  let : DiscreteTopology A := inferInstanceAs (DiscreteTopology ↥(fixed M d))
  let c (x y : Γ) : A := ⟨u.val (j x) (j y),valfixed _ _⟩
  have cc : Continuous (uncurry c) :=
    (u.cont.comp (j.continuous.prodMap j.continuous)).subtype_mk _
  have dc (x y t : Γ) : A.ρ x (c y t) - c (x*y) t + c x (y*t) - c x y = 0 := by
    apply Subtype.ext
    change M.ρ (j x) (u.val (j y) (j t)) - u.val (j (x*y)) (j t) +
      u.val (j x) (j (y*t)) - u.val (j x) (j y) = 0
    rw [map_mul,map_mul]
    exact u.cycle _ _ _
  obtain ⟨z,hz⟩ := Two.of_fun c cc dc
  let : Subsingleton (A.H 2) := A.subsingleton_H_zhat 2 (by decide)
  obtain ⟨a,ca,ha⟩ := z.zero_iff.mp (Subsingleton.elim _ _)
  refine ⟨fun g => (a (d g)).val,continuous_subtype_val.comp (ca.comp d.continuous),?_,?_⟩
  · intro i hi
    simp only [show d i = 1 from hi,map_one]
  · intro x y
    have e := congrArg Subtype.val ((ha (d x) (d y)).trans (hz _ _))
    change _ = u.val (j (d x)) (j (d y)) at e
    rw [diff,map_mul,rho_residue split,← eqv x y]
    exact e

#print axioms last_normalization

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {q : D →ₜ* G} {B : Subgroup D} {p : Nat.Primes}

/-- Vanishing and cocycle count after removing the full inertia group
or at least its wild p-part. -/
lemma solve_local {deg : D →ₜ* Γ} {s : Γ →ₜ* D} (split : ∀ t, deg (s t) = t)
    (weak : wild p deg.ker ≤ B) (sub : B ≤ deg.ker) (kill : B ≤ q.ker)
    (hk : KilledBy p.val M) : Nonempty (LocalSolutions M q B) := by
  have key (z : Two M) : ∃ a : D → M, Continuous a ∧
      (∀ x y, diff (M.res q) a x y = z.val (q x) (q y)) ∧ ∀ x ∈ B, a x = a 1 := by
    obtain ⟨Q,g,fin,f,ho,hf,triv,small⟩ := pull_record z q
    have cl : IsClosed (deg.ker : Set D) := isClosed_singleton.preimage deg.continuous
    have hp := p.prop.coprime_iff_not_dvd.mpr ((wild_test f ho cl).mp
      (weak.trans (kill.trans hf)))
    let m : Mean deg.ker f (M.res q) := buildMean hp hk
    obtain ⟨a,w,ca,ha,hw,w0,sw⟩ := first_normalization m (z.pull q) triv small
    obtain ⟨b,u,cb,hb,hu,r,l⟩ := second_normalization m w w0 sw
    obtain ⟨c,cc,hc,e⟩ := last_normalization split u r l
    refine ⟨c + b + a,(cc.add cb).add ca,?_,?_⟩
    · intro x y
      rw [diff_add,diff_add,e,hu,hw,sub_add_cancel,sub_add_cancel,Two.pull_val]
    · intro x hx
      simp only [Pi.add_apply,hc _ (sub hx),hb _ (sub hx),hb _ deg.ker.one_mem,ha _ (hf (kill hx))]
  choose a ca ha va using key
  obtain ⟨z,inj,vz⟩ := local_family (M:=M.res q) split sub (by
    intro g hg x
    change M.ρ (q g) x = x
    rw [show q g = 1 from kill hg,map_one]
    rfl)
  exact ⟨⟨kill,a,ca,ha,va,z,inj,vz⟩⟩

#print axioms solve_local

end Harbater.Relations
