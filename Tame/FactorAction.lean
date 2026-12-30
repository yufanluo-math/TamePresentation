module
public import Tame.ChiefQuotient

@[expose] public section

/-! Coordinates on an arbitrary minimal normal subgroup, relative to a transversal. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction

variable {Ω S : Type u} [MulAction G Ω] [Group S]
variable (N : Subgroup G) [N.Normal] (t : Transversal G Ω)

structure Factors (N : Subgroup G) [N.Normal] (t : Transversal G Ω) (S : Type u) [Group S] where
  phi : t.stab →* MulAut S
  split : N ≃* (Ω → S)
  trivial (n : N) (i : Ω) : (n:G) • i = i
  compatible (g : G) (n : N) (i : Ω) :
    split (actN N g n) i = phi (t.loop g i) (split n (g⁻¹ • i))

namespace Factors

variable {N t} (d : Factors N t S)

def label (g : G) (i : Ω) : MulAut S := d.phi (t.loop g i)

lemma label_mul (g h : G) (i) :
    d.label (g*h) i = d.label g i * d.label h (g⁻¹ • i) := by
  rw [label,t.loop_mul,map_mul]; rfl

lemma label_inv (g : G) (i) :
    d.label g⁻¹ (g⁻¹ • i) = (d.label g i)⁻¹ := by
  have a := d.label_mul g g⁻¹ i
  rw [mul_inv_cancel,show d.label 1 i = 1 by simp [label]] at a
  exact eq_inv_of_mul_eq_one_right a.symm

include d in
lemma inv_trivial (n : N) (i : Ω) : (n:G)⁻¹ • i = i :=
  d.trivial n⁻¹ i

def proj (i : Ω) : N →* S where
  toFun a := d.split a i
  map_one' := by simp
  map_mul' _ _ := by simp

lemma proj_onto (i) : Surjective (d.proj i) := by
  intro a
  obtain ⟨n,hn⟩ := d.split.surjective (fun _ => a)
  exact ⟨n,congrFun hn i⟩

lemma label_inner (a : N) (i) : d.label (a : G) i = MulAut.conj (d.split a i) := by
  apply DFunLike.ext
  intro s
  obtain ⟨b,rfl⟩ := d.proj_onto i s
  have h := d.compatible (a:G) b i
  rw [d.inv_trivial,show actN N (a:G) b = a * b * a⁻¹ from rfl,
    map_mul,map_mul,map_inv] at h
  exact h.symm

lemma label_lift (a : N) (g : G) (i) :
    d.label ((a:G)*g) i = MulAut.conj (d.split a i) * d.label g i := by
  rw [label_mul,d.inv_trivial,label_inner]

lemma inner_le : (MulAut.conj : S →* MulAut S).range ≤ d.phi.range := by
  rintro _ ⟨s,rfl⟩
  obtain ⟨a,rfl⟩ := d.proj_onto t.pt s
  exact ⟨t.loop (a:G) t.pt,d.label_inner a t.pt⟩

end Factors

variable (M : Subgroup N) [M.Normal]
variable (r : Transversal G (Positions N M))

def coord (i : Positions N M) : N →* (N ⧸ M) :=
  (QuotientGroup.mk' M).comp (actN N (r.rep i)⁻¹).toMonoidHom

lemma coord_surj (i) : Surjective (coord N M r i) :=
  (QuotientGroup.mk'_surjective M).comp (actN N (r.rep i)⁻¹).surjective

lemma coord_ker (i) (a : N) :
    a ∈ (coord N M r i).ker ↔ actN N (r.rep i)⁻¹ a ∈ M := by
  rw [MonoidHom.mem_ker]
  exact QuotientGroup.eq_one_iff _

lemma coord_distinct (hr : r.pt = origin N M) :
    Injective (fun i => (coord N M r i).ker) := by
  intro i j he
  dsimp only at he
  have q (l) : (QuotientGroup.mk (r.rep l) : Positions N M) = l :=
    (at_origin N M _).symm.trans (hr ▸ r.move l)
  apply (q i).symm.trans
  refine Eq.trans ?_ (q j)
  rw [QuotientGroup.eq]
  intro a
  have h : actN N (r.rep j) a ∈ (coord N M r i).ker ↔
      actN N (r.rep j) a ∈ (coord N M r j).ker := by rw [he]
  rw [coord_ker,coord_ker,← MulAut.mul_apply,← map_mul,← MulAut.mul_apply,
      ← map_mul,inv_mul_cancel,map_one] at h
  exact h

def gateMap (hr : r.pt = origin N M) : r.stab →* guardSub N M :=
  inclusion (fun g hg => (stab_origin N M g).mp (by rw [← hr]; exact hg))

def gate (hr : r.pt = origin N M) : r.stab →* MulAut (N ⧸ M) :=
  (onGuard N M).comp (gateMap N M r hr)

lemma coord_action (hr : r.pt = origin N M) (g : G) (a : N) (i) :
    coord N M r i (actN N g a) =
      gate N M r hr (r.loop g i) (coord N M r (g⁻¹ • i) a) := by
  change QuotientGroup.mk' M (actN N (r.rep i)⁻¹ (actN N g a)) =
    QuotientGroup.mk' M (actN N ((r.rep i)⁻¹ * g * r.rep (g⁻¹ • i))
     (actN N (r.rep (g⁻¹ • i))⁻¹ a))
  rw [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,mul_inv_cancel_right]

end Tame.Lifting
