module
public import Harbater.TreeRecovery
public import Harbater.InnerCocycles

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

lemma sharp_many [Finite Ω] [IsSimpleGroup S] [Finite S] [Finite G]
    (T : Tree x t) (ha : ¬ IsMulCommutative S) (p : SimplePair.{u}) (s : Schreier.{u})
    {c : ℝ} (hc : 0 ≤ c) (hb : LogBound G c) (hx : span x ⊔ N = ⊤)
    (hm : c + 2 < (m : ℝ)) :
    Nat.card S ^ (m * Nat.card Ω - 1) ≤ Nat.card (d.Choices x) := by
  have : Nonempty Ω := ⟨t.pt⟩
  have ht := T.count_edges
  have hi := d.outer_rank s hc hb
  have ht' : (m:ℝ) * Nat.card Ω + 1 ≤ (T.count:ℝ) + Nat.card Ω := by
    exact_mod_cast (Nat.succ_le_of_lt ht)
  have pos : (1:ℝ) ≤ Nat.card Ω := by exact_mod_cast Nat.card_pos (α := Ω)
  have large : Group.rank (d.image ⧸ d.inside) + 2 ≤ T.count := by
    have e := mul_lt_mul_of_pos_right hm (show (0:ℝ) < Nat.card Ω by linarith)
    have k : (Group.rank (d.image ⧸ d.inside) : ℝ) + 1 < T.count := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast k)
  have low := count_labels d.inside (d.raw T) (d.raw_generates T hx)
    (d.inside_pair ha p) large (d.inside_card ha)
  rw [← Nat.card_congr (d.identifyInside ha).toEquiv] at low
  have high := Nat.card_le_card_of_injective _ (d.root_injective T ha)
  rw [Nat.card_prod,d.root_card] at high
  refine le_trans ?_ ((Nat.mul_le_mul_left _ low).trans high)
  rw [← pow_add]
  exact Nat.pow_le_pow_right Nat.card_pos (by omega)

#print axioms sharp_many
end Factors

end Tame.Lifting
