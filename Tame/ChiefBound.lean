module
public import Tame.DiagonalFiber
public import Tame.ExponentGap
public import Tame.Factorization

@[expose] public section

/-! Counting all lifts across an arbitrary nonabelian minimal normal subgroup. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

abbrev Complements (x : Fin m → G) := {a : d.Choices x // d.subgroup a ⊓ N = ⊥}

lemma complement_bound [Finite G] (hx : Projects N x) :
    Nat.card (d.Complements x) ≤ Nat.card (Z1 (actN N)) := by
  choose f hf using fun a : d.Complements x =>
    complement_cocycle (d.projects_subgroup hx a.val) a.property
  have value (a : d.Complements x) (j) : (f a).val (x j) = a.val.val j :=
    unique_displacement a.property (hf a (x j)) (mem_span (liftTuple N x a.val.val) j)
  refine Nat.card_le_card_of_injective f fun a b e => ?_
  apply Subtype.ext
  apply Subtype.ext
  funext j
  rw [← value a,← value b,e]

lemma partition_count [Finite G] (x : Fin m → G) :
    Nat.card (d.Choices x) = Nat.card (d.Complements x) + Nat.card (d.Diagonal x) := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun a : d.Choices x => d.subgroup a ⊓ N = ⊥)).symm

include d in
theorem rank_impossible [Finite G] [Finite S] [Finite Ω] [IsSimpleGroup S]
    (p : SimplePair.{u}) (s : Schreier.{u}) (ha : ¬ IsMulCommutative S)
    (T : Tree x t) (hx : Projects N x) {c : ℝ} (hc : 0 ≤ c) (hb : LogBound G c)
    (hm : c + 16 ≤ (m:ℝ)) (hr : m < Group.rank G) : False := by
  have : Nonempty Ω := ⟨t.pt⟩
  have : Nontrivial N := (N.nontrivial_iff_ne_bot).mpr (by
    intro he
    obtain ⟨a,h⟩ := exists_ne (1:S)
    obtain ⟨n,rfl⟩ := d.proj_onto t.pt a
    have en : n = 1 := Subtype.ext (N.eq_bot_iff_forall.mp he n n.property)
    exact h (en ▸ (d.proj t.pt).map_one))
  have hl : 16 ≤ m := by exact_mod_cast (show (16 : ℝ) ≤ (m:ℝ) by linarith)
  have lb := d.many_choices T ha p s hc hb (projects_sup N hx) hm
  have hz : Nat.card (Z1 (actN N)) ≤ Nat.card N ^ (m-5) := by
    by_contra! k
    have v : Abundant G (m-5) := ⟨N,inferInstance,inferInstance,inferInstance,actN N,k.le⟩
    have e := v.le hb
    rw [Nat.cast_sub (by omega)] at e
    norm_num at e
    linarith
  have ub := Nat.add_le_add ((d.complement_bound hx).trans hz) (d.diagonal_count p ha hx hr)
  rw [d.partition_count] at lb
  rw [Nat.card_congr d.split.toEquiv,Nat.card_fun] at ub
  exact (strict_gap Finite.one_lt_card hl Nat.card_pos T.count_edges).not_ge (lb.trans ub)

end Factors

theorem chief_bound [Finite G] (p : SimplePair.{u}) (s : Schreier.{u})
    {c : ℝ} (hc : 0 ≤ c) (hb : LogBound G c) (hm : c + 16 ≤ (m:ℝ))
    (N : Subgroup G) [N.Normal] (hn : IsChief N) (hq : Group.rank (G ⧸ N) ≤ m) :
    Group.rank G ≤ m := by
  by_contra! hr
  by_cases ha : IsMulCommutative N
  · have he := (abelian_step hr N hn hq).le hb
    linarith
  have := N.nontrivial_iff_ne_bot.mpr hn.1
  obtain ⟨M,_,hs⟩ := simple_quotient (G := N)
  obtain ⟨x,hx⟩ := (projects_iff N).mp hq
  obtain ⟨r,ho,⟨T⟩⟩ := exists_tree x (origin N M) N (projects_sup N hx) (acts_trivially N M)
  exact (factorize N M r ho hn ha).rank_impossible p s (simple_noncomm N M r ho hn ha)
    T hx hc hb hm hr

end Tame.Lifting

