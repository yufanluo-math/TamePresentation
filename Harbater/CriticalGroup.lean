module
public import Harbater.StrictCount
public import Harbater.ManyChoices

@[expose] public noncomputable section
namespace Tame.Lifting
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

include d in
theorem sharp_rank_impossible [Finite G] [Finite S] [Finite Ω] [IsSimpleGroup S]
    (p : SimplePair.{u}) (s : Schreier.{u}) (ha : ¬ IsMulCommutative S)
    (T : Tree x t) (hx : Projects N x) {c : ℝ} (hc : 0 ≤ c) (hb : LogBound G c)
    (hm : c + 2 < (m:ℝ)) (hr : m < Group.rank G) : False := by
  have : Nonempty Ω := ⟨t.pt⟩
  have : Nontrivial N := (N.nontrivial_iff_ne_bot).mpr (by
    intro he
    obtain ⟨a,h⟩ := exists_ne (1:S)
    obtain ⟨n,rfl⟩ := d.proj_onto t.pt a
    have en : n = 1 := Subtype.ext (N.eq_bot_iff_forall.mp he n n.property)
    exact h (en ▸ (d.proj t.pt).map_one))
  have h₁ := d.exponent_at_least_one ha hb
  have hl : 4 ≤ m := Nat.succ_le_of_lt (show 3 < m from by
    exact_mod_cast (show (3:ℝ) < m by linarith))
  have lb := d.sharp_many T ha p s hc hb (projects_sup N hx) hm
  have hz : Nat.card (Z1 (actN N)) ≤ Nat.card N ^ (m-2) := by
    by_contra! k
    have v : Abundant G (m-2) := ⟨N,inferInstance,inferInstance,inferInstance,actN N,k.le⟩
    have e := v.le hb
    rw [Nat.cast_sub (by omega)] at e
    norm_num at e
    linarith
  have ub := d.complement_bound hx |>.trans hz
  rw [d.partition_count] at lb
  rw [Nat.card_congr d.split.toEquiv,Nat.card_fun] at ub
  have hs := card_five ha
  cases isEmpty_or_nonempty (d.Diagonal x) with
  | inl h =>
    have eq : Nat.card (d.Diagonal x) = 0 := by simp
    rw [eq,add_zero] at lb
    rw [← pow_mul,mul_comm (Nat.card Ω) (m-2)] at ub
    have p₀ := Nat.card_pos (α:=Ω)
    have h' : (m-2)*Nat.card Ω < m*Nat.card Ω - 1 := by
      have := Nat.mul_le_mul_right (Nat.card Ω) hl
      rw [Nat.sub_mul]
      omega
    exact (Nat.pow_lt_pow_right (show 1 < Nat.card S by omega) h').not_ge (lb.trans ub)
  | inr h =>
    obtain ⟨a⟩ := h
    have ht := d.two_points ha hx hr a
    have vd := d.compressed_count p ha hx hl hr
    exact (strict_count hs ht hl).not_ge (lb.trans (Nat.add_le_add ub vd))

end Factors

theorem sharp_chief_bound [Finite G] (p : SimplePair.{u}) (s : Schreier.{u})
    {c : ℝ} (hc : 0 ≤ c) (hb : LogBound G c) (hm : c + 2 < (m:ℝ))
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
  exact (factorize N M r ho hn ha).sharp_rank_impossible p s (simple_noncomm N M r ho hn ha)
    T hx hc hb hm hr



#print axioms sharp_chief_bound

end Tame.Lifting
