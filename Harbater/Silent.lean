module
public import Harbater.Obstruction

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

/-- Elements invisible at all positions of a cochain. -/
def silent {V : Type*} (a : H → V) : Subgroup H where
  carrier := {n | ∀ x y, a (x*n*y) = a (x*y)}
  one_mem' := fun _ _ => by rw [mul_one]
  mul_mem' := by
    intro m n hm hn x y
    rw [← mul_assoc, hn]
    exact hm x y
  inv_mem' := by
    intro n hn x y
    simpa using (hn (x*n⁻¹) y).symm

instance silent_normal {V : Type*} (a : H → V) : (silent a).Normal where
  conj_mem n hn g x y := by
    have h := hn (x*g) (g⁻¹*y)
    simpa only [mul_assoc, mul_inv_cancel_left] using h

lemma silent_closed {V : Type*} [TopologicalSpace V] [T2Space V] {a : H → V}
    (h : Continuous a) : IsClosed (silent a : Set H) := by
  simp only [show (silent a : Set H) =
    ⋂ x : H, ⋂ y : H, {n | a (x*n*y) = a (x*y)} from by
      ext n; simp only [Set.mem_iInter,Set.mem_ofPred_eq]; rfl]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (by fun_prop) continuous_const

omit [TopologicalSpace H] [IsTopologicalGroup H] in
lemma of_silent {V : Type*} {a : H → V} {n : H} (h : n ∈ silent a) :
    a n = a 1 := by simpa using h 1 1

def Relative (φ : H →ₜ* G) (M : CRep R G) (a : H → M) : Prop :=
  ∀ x x' y y', φ x = φ x' → φ y = φ y' →
    diff (M.res φ) a x y = diff (M.res φ) a x' y'

namespace Relative
variable {a b : H → M}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma sub (ha : Relative φ M a) (hb : Relative φ M b) : Relative φ M (a-b) := by
  intro x x' y y' e f
  rw [diff_sub,diff_sub,ha _ _ _ _ e f,hb _ _ _ _ e f]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma mul (h : Relative φ M a) {n : H} (hn : φ n = 1) (y : H) :
    a (n*y) = a y + (a n - a 1) := by
  have e := h n 1 y y (hn.trans (map_one φ).symm) rfl
  change M.ρ (φ n) (a y) - a (n*y) + a n = M.ρ (φ 1) (a y) - a (1*y) + a 1 at e
  rw [hn,map_one φ,one_mul,map_one M.ρ] at e
  change a y - a (n*y) + a n = a y - a y + a 1 at e
  rw [sub_self,zero_add] at e
  calc a (n*y) = a y + (a n - (a y - a (n*y) + a n)) := by abel
       _ = _ := by rw [e]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma invisible (h : Relative φ M a) {n : H} (hn : φ n = 1) (hz : a n = a 1) :
    n ∈ silent a := by
  intro x y
  have e := h x x (n*y) y rfl (by rw [map_mul,hn,one_mul])
  unfold diff at e
  rw [h.mul hn, hz, sub_self,add_zero] at e
  rw [mul_assoc]
  exact sub_right_injective (add_right_cancel e)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma descends [CompactSpace H] [T2Space G] (hs : Surjective φ)
    (ca : Continuous a) (kill : φ.ker ≤ silent a) : ∃ b : G → M, Continuous b ∧ ∀ x, b (φ x) = a x := by
  apply descend_fun φ φ.continuous hs a ca
  intro x y e
  have k := kill (show x*y⁻¹ ∈ φ.ker by
    change φ _ = _
    rw [map_mul,map_inv,e,mul_inv_cancel])
  simpa using k 1 y

end Relative

end Harbater.Relations
