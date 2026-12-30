module
public import Harbater.ClosedNormal
public import Harbater.SmallUnits
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public noncomputable section
namespace Harbater.Relations
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function Subgroup
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {I : Subgroup D} {p : Nat.Primes}

/-- An element all of whose finite projections have p-power order. -/
def Primary (p : Nat.Primes) (x : D) : Prop :=
  ∀ U : OpenNormalSubgroup D, ∃ j : ℕ, x^(p.val^j) ∈ U

def wild (p : Nat.Primes) (I : Subgroup D) : Subgroup D :=
  (normalClosure {x : D | x ∈ I ∧ Primary p x}).topologicalClosure

instance : (wild p I).Normal := Subgroup.is_normal_topologicalClosure _

lemma wild_closed : IsClosed (wild p I : Set D) := isClosed_closure

lemma wild_le [I.Normal] (hi : IsClosed (I : Set D)) : wild p I ≤ I :=
  topologicalClosure_minimal _ (normalClosure_le_normal fun _ hx => hx.1) hi

lemma wild_mono {J : Subgroup D} (hj : J.Normal) (hc : IsClosed (J : Set D))
    (h : ∀ x ∈ I, Primary p x → x ∈ J) : wild p I ≤ J :=
  topologicalClosure_minimal _ (normalClosure_le_normal fun x hx => h x hx.1 hx.2) hc

variable {Q : Type*} [Group Q] (f : D →* Q) (ho : IsOpen (f.ker : Set D))
include ho

omit [IsTopologicalGroup D] in
lemma Primary.raised {x : D} (h : Primary p x) : ∃ j : ℕ, f x^(p.val^j) = 1 := by
  obtain ⟨j,hj⟩ := h ⟨⟨f.ker,ho⟩,inferInstance⟩
  exact ⟨j,(map_pow _ _ _).symm.trans hj⟩

variable [Finite Q] [CompactSpace D]

omit [Finite Q] in
lemma lift_primary (hi : IsClosed (I : Set D)) (x : D) (hx : x ∈ I)
    (hp : orderOf (f x) = p.val) : ∃ y ∈ I, Primary p y ∧ f y ≠ 1 := by
  let ι := OpenNormalSubgroup D
  have : Nonempty ι := ⟨{toSubgroup := ⊤, isOpen' := isOpen_univ}⟩
  let B (U : ι) : Set D := (I : Set D) ∩ (f.ker : Set D)ᶜ ∩ {y | ∃ j : ℕ, y^(p.val^j) ∈ U}
  have cl (U : ι) : IsClosed (B U) := by
    apply (hi.inter ho.isClosed_compl).inter
    let g := QuotientGroup.mk' U.toSubgroup
    let A := {z : D ⧸ U.toSubgroup | ∃ j : ℕ, z^(p.val^j) = 1}
    have e : {y : D | ∃ j : ℕ, y^(p.val^j) ∈ U} = g ⁻¹' A := by
      ext y
      change _ ↔ ∃ j : ℕ, g y^(p.val^j) = 1
      apply exists_congr
      intro j
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).symm
    rw [e]
    exact (isClosed_discrete A).preimage QuotientGroup.continuous_mk
  have ne (U : ι) : (B U).Nonempty := by
    let n := Nat.card (D ⧸ U.toSubgroup)
    let m := ordCompl[p.val] n
    have cop : p.val.Coprime m := Nat.coprime_ordCompl p.prop (Nat.card_pos.ne')
    refine ⟨x^m,⟨I.pow_mem hx m,fun h => ?_⟩,n.factorization p.val,?_⟩
    · have h0 : f (x^m) = 1 := h
      rw [map_pow] at h0
      exact p.prop.coprime_iff_not_dvd.mp cop (hp ▸ orderOf_dvd_of_pow_eq_one h0)
    · let g := QuotientGroup.mk' U.toSubgroup
      have eq : m * p.val^(n.factorization p.val) = n :=
        (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n p.val)
      rw [← pow_mul,eq]
      apply (QuotientGroup.eq_one_iff (N:=U.toSubgroup) _).mp
      change g _ = _
      rw [map_pow]
      exact pow_card_eq_one'
  have anti : Monotone B := by
    rintro U V e z ⟨hz,j,hj⟩
    exact ⟨hz,j,e hj⟩
  have dir : Directed (· ⊇ ·) B := fun U V => ⟨U ⊓ V,anti inf_le_left,anti inf_le_right⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B dir ne
    (fun i => (cl i).isCompact) cl
  have h := (Set.mem_iInter.mp hz (Classical.arbitrary ι)).1
  exact ⟨z,h.1,fun U => (Set.mem_iInter.mp hz U).2,h.2⟩

#print axioms lift_primary

lemma wild_test (hi : IsClosed (I : Set D)) : wild p I ≤ f.ker ↔
    ¬p.val ∣ Nat.card (I.map f) := by
  constructor
  · intro h hd
    obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' p.val hd
    have ord : orderOf y.val = p.val := (orderOf_injective _ (I.map f).subtype_injective y).trans hy
    obtain ⟨x,hx,e⟩ := y.prop
    obtain ⟨z,hz,t,ne⟩ := lift_primary f ho hi x hx (e.symm ▸ ord)
    exact ne (h (le_topologicalClosure _ (subset_normalClosure ⟨hz,t⟩)))
  · intro h
    apply wild_mono inferInstance (f.ker.isClosed_of_isOpen ho)
    intro x hx hx'
    obtain ⟨j,hj⟩ := hx'.raised f ho
    exact coprime_cancel ((p.prop.coprime_iff_not_dvd.mpr h).pow_left j) hj
      (congrArg Subtype.val (pow_card_eq_one' (x := (⟨f x,mem_map_of_mem f hx⟩ : I.map f))))

#print axioms wild_test

end Harbater.Relations
