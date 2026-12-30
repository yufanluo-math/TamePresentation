module
public import Tame.Decomposition
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-! The tame inertia character on a global cotangent line. -/
@[expose] public section
noncomputable section
namespace Harbater
open Tame NumberField IsDedekindDomain
open scoped NumberField Pointwise
attribute [local instance] Ideal.Quotient.field
set_option backward.isDefEq.respectTransparency false
namespace Tangent
variable {R G : Type*} [CommRing R] [Group G] [MulSemiringAction G R]
  {P : Ideal R} {g : G}

lemma preserve (hg : g ∈ P.inertia G) {x : R} (hx : x ∈ P) : g • x ∈ P := by
  simpa only [sub_add_cancel] using add_mem (Ideal.mem_inertia.mp hg x) hx

lemma preserve_two (hg : g ∈ P.inertia G) {x : R} (hx : x ∈ P^2) : g • x ∈ P^2 := by
  rw [sq] at hx ⊢
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [smul_mul']
    exact Ideal.mul_mem_mul (preserve hg ha) (preserve hg hb)
  · intro a b ha hb
    rw [smul_add]
    exact add_mem ha hb

lemma graded (hg : g ∈ P.inertia G) (h : ∀ y ∈ P, g • y - y ∈ P^2)
    (m : ℕ) (y : R) (hy : y ∈ P^m) : g • y - y ∈ P^(m+1) := by
  induction m generalizing y with
  | zero => rw [zero_add,pow_one]; exact Ideal.mem_inertia.mp hg y
  | succ m ih =>
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      rw [smul_mul', show (g • a) * (g • b) - a * b =
        (g • a - a) * (g • b) + a * (g • b - b) by ring]
      apply add_mem
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih a ha) (preserve hg hb)
      · rw [show m.succ + 1 = m + 2 from rfl, pow_add]
        exact Ideal.mul_mem_mul ha (h b hb)
    · intro a b ha hb
      rw [smul_add, add_sub_add_comm]
      exact add_mem ha hb

/-- An automorphism of invertible order invisible on the first graded
piece acts identically on the entire ring. -/
lemma rigid [IsDomain R] [IsNoetherianRing R] [P.IsMaximal]
    (hg : g ∈ P.inertia G) (h : ∀ y ∈ P, g • y - y ∈ P^2)
    {n : ℕ} (hn : g ^ n = 1) (hchar : (n : R) ∉ P) (x : R) : g • x = x := by
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← P.iInf_pow_eq_bot_of_isDomain
    Ideal.IsPrime.ne_top', Ideal.mem_iInf]
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have step (i : ℕ) : g^i • x - x - (i : R) * (g • x - x) ∈ P^(m+1) := by
      induction i with
      | zero => simp
      | succ i hi =>
        have hi' : g^i • x - x ∈ P^m := by
          have hh := add_mem (Ideal.pow_le_pow_right (Nat.le_succ m) hi)
            ((P^m).mul_mem_left (i:R) ih)
          simpa only [sub_add_cancel] using hh
        have hd := graded hg h m _ hi'
        rw [smul_sub, ← mul_smul, ← pow_succ'] at hd
        rw [Nat.cast_succ, add_mul, one_mul]
        convert add_mem hd hi using 1
        abel
    have he := step n
    rw [hn, one_smul, sub_self, zero_sub, neg_mem_iff] at he
    exact (Ideal.IsMaximal.mul_mem_pow P he).resolve_left hchar

section
variable [IsDedekindDomain R] (v : HeightOneSpectrum R)
local notation "Q" => v.asIdeal

lemma scalar {π : R} (hp : π ∈ Q) (hp' : π ∉ Q^2) (y : R) (hy : y ∈ Q) :
    ∃ a : R, y - a * π ∈ Q^2 := by
  let J := Ideal.span {π}
  have h : Q ^ 1 ∣ J := by
    rw [pow_one, Ideal.dvd_iff_le]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hp
  have hn : ¬ Q ^ (1+1) ∣ J :=
    (Ideal.dvd_iff_le.trans (Ideal.span_singleton_le_iff_mem _)).not.mpr hp'
  have eq : Q ^ 2 ⊔ J = Q := by
    rw [Ideal.irreducible_pow_sup_of_ge v.irreducible 2,
      multiplicity_eq_of_dvd_of_not_dvd h hn, pow_one]
    rw [emultiplicity_eq_of_dvd_of_not_dvd h hn]
    exact_mod_cast (by decide : 1 ≤ (2:ℕ))
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp (eq.symm.le hy)
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hc
  exact ⟨a,by rw [← he, mul_comm a, add_sub_cancel_right]; exact hb⟩

lemma coefficient {π x a b : R} (hp : π ∉ Q^2) (ha : x - a * π ∈ Q^2)
    (hb : x - b * π ∈ Q^2) : Ideal.Quotient.mk Q a = Ideal.Quotient.mk Q b := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  have e : (a - b) * π ∈ Q ^ 2 := by
    convert sub_mem hb ha using 1
    ring
  exact (Ideal.IsMaximal.mul_mem_pow Q e).resolve_right hp

omit [IsDedekindDomain R] in
lemma transform {π a b y : R} (hp : π ∈ Q) (hg : g ∈ (Q).inertia G)
    (ha : g • π - a * π ∈ Q^2) (hb : y - b * π ∈ Q^2) :
    g • y - a * b * π ∈ Q^2 := by
  have e := preserve_two hg hb
  rw [smul_sub, smul_mul'] at e
  have e' : (g • b - b) * (a * π) ∈ Q^2 := by
    rw [sq]
    exact Ideal.mul_mem_mul (Ideal.mem_inertia.mp hg b) ((Q).mul_mem_left a hp)
  convert add_mem (add_mem e ((Q^2).mul_mem_left (g • b) ha)) e' using 1
  ring

lemma cyclic [Finite (R ⧸ Q)] [Finite G] (hf : ∀ g : G, (∀ x : R, g • x = x) → g = 1)
    (hc : (Nat.card ((Q).inertia G) : R) ∉ Q) :
    IsCyclic ((Q).inertia G) ∧ (Q^2).inertia G = ⊥ := by
  obtain ⟨π,hp,hp'⟩ := Ideal.exists_mem_pow_notMem_pow_succ Q v.ne_bot
    Ideal.IsPrime.ne_top' 1
  rw [pow_one] at hp
  choose a ha using fun g : (Q).inertia G => scalar v hp hp' (g.val • π) (preserve g.property hp)
  have fixed (g : (Q).inertia G) (he : g.val • π - 1 * π ∈ Q^2) : g = 1 := by
    apply Subtype.ext
    apply hf
    apply rigid g.property _ (congrArg Subtype.val (pow_card_eq_one' (x := g))) hc
    intro y hy
    obtain ⟨b,hb⟩ := scalar v hp hp' y hy
    have h := transform v hp g.property he hb
    rw [one_mul] at h
    simpa only [sub_sub_sub_cancel_right] using sub_mem h hb
  let f : (Q).inertia G →* (R ⧸ Q) :=
    { toFun := fun g => Ideal.Quotient.mk Q (a g)
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk Q)]
        exact coefficient v hp' (ha 1) (by simp)
      map_mul' := fun g h => by
        rw [← map_mul]
        exact coefficient v hp' (ha (g*h)) (by
          rw [Subgroup.coe_mul, mul_smul]
          exact transform v hp g.property (ha g) (ha h)) }
  constructor
  · apply isCyclic_of_injective f.toHomUnits
    rw [← MonoidHom.ker_eq_bot_iff]
    refine bot_unique fun g hg => Subgroup.mem_bot.mpr (fixed g ?_)
    have he : Ideal.Quotient.mk Q (a g) = Ideal.Quotient.mk Q 1 := by
      rw [map_one]
      exact congrArg Units.val (MonoidHom.mem_ker.mp hg)
    have hh : (a g - 1) * π ∈ Q^2 := by
      rw [sq]
      exact Ideal.mul_mem_mul ((Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mp he) hp
    convert add_mem (ha g) hh using 1
    ring
  · refine bot_unique fun g hg => Subgroup.mem_bot.mpr ?_
    have hm : g ∈ (Q).inertia G :=
      Ideal.mem_inertia.mpr fun x => Ideal.pow_le_self (by decide : 2 ≠ 0)
        (Ideal.mem_inertia.mp hg x)
    exact congrArg Subtype.val (fixed ⟨g,hm⟩ (by rw [one_mul];exact Ideal.mem_inertia.mp hg π))
end
end Tangent
end Harbater
