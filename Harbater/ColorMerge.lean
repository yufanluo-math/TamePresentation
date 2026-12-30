module
public import Harbater.UniformRoom
public import Harbater.LocalCuts

@[expose] public noncomputable section
namespace Harbater.Window
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSD BSD.SharedCat BSD.P2
open scoped Classical Cut ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

open Log P3 P3.CoeffMod Realization Box Rect Subobject
open Probe Probe.Stone PairSheet
variable {R : Realization} {k : Bool ↪ ℝ} {m : ℕ} [NeZero m]
  {D : Pole × Pole} {U : R.sat.C}
open Tame
variable [R.World] {E : Level} {i j : Bool} {n : ℕ}
variable {S : Support} {V : Cut Pole} {b c d : Paint E} {p t : Cut ℝ}

variable {I : Type*} {s : Finset I} {P : I → Paint E} {W : Cut Pole}

def distinctColors (P : I → Paint E) (s : Finset I) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Two (P a).val (P b).val

lemma two_sum {a : I} (h : ∀ b ∈ s, Two (P a).val (P b).val) :
    Two (P a).val (∑ b ∈ s, P b).val := by
  intro g
  by_cases e : (P a).val g = 0
  · exact Or.inl e
  right
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    change (P b).val g + (∑ c ∈ s, P c).val g = 0
    rw [(h b (Finset.mem_insert_self ..) g).resolve_left e,zero_add]
    exact ih fun c hc => h c (Finset.mem_insert_of_mem hc)

lemma pair_paid (paid : Paid E n i j W) (h : Two c.val d.val) :
    ∃ t, FrameRule (paint i j n c) (paint i j n d) (bar i W t) := by
  let u : E.G → ℝ := c.val + d.val
  have nn : ∀ g, 0 ≤ u g := (c+d).prop
  exact ⟨⟨∑ g, u g,Finset.sum_nonneg (fun g _ => nn g)⟩,
    paid h fun g => Finset.single_le_sum (f:=u) (fun i _ => nn i) (Finset.mem_univ g)⟩

lemma color_inf (hij : i ≠ j) (paid : Paid E n i j W) (b : Paint E)
    (hd : distinctColors P s) (hs : s.Nonempty) :
    s.inf (fun a => focus R k m D (paint i j n (P a + b))) =
      focus R k m D (paint i j n ((∑ a ∈ s, P a) + b)) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rw [Finset.inf_insert,Finset.sum_insert ha]
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
    have rest : distinctColors P s := fun u hu v hv =>
      hd u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    rw [ih rest hne]
    obtain ⟨t,ht⟩ := pair_paid (c:=P a) (d:=∑ c ∈ s, P c) paid
      (two_sum fun c hc => hd a (Finset.mem_insert_self ..) c
        (Finset.mem_insert_of_mem hc) (by rintro rfl; exact ha hc))
    exact focus_meet hij ht b

/-- The loss in depth is paid only once. The coefficient cap can be
chosen arbitrarily, including two. The common mark supplying disjoint
intersections need not be the guard in the conclusion. -/
theorem color_merge {B : ℝ} (hij : i ≠ j) (paid : Paid E n i j W)
    (room : RoomFor D i j E n V B)
    (hs : s.Nonempty) (hd : distinctColors P s)
    (cap : Below ((∑ a ∈ s, P a) + b).val B)
    (hp : (p+t).val ≤ 12)
    (guards : ∀ a ∈ s, IsGuard (film R k m)
      [paint i j n (P a),paint i j n (∑ c ∈ s.erase a, P c)] (bar i V t)) :
    s.inf (fun a => focus R k m D (paint i j n (P a + b)) ⊔ focus R k m D (bar i V (p+t))) ≤
      focus R k m D (paint i j n ((∑ a ∈ s, P a) + b)) ⊔ focus R k m D (bar i V p) := by
  let Z := fun a => focus R k m D (paint i j n (P a + b))
  let A := fun a => focus R k m D (paint i j n ((∑ c ∈ s.erase a, P c) + b)) ⊓
      focus R k m D (bar i V p)
  let x := s.inf (fun a => Z a ⊔ focus R k m D (bar i V (p+t)))
  have l (a) (_ : a ∈ s) : Z a ≤ focus R k m D (paint i j n b) :=
    focus_anti (paint_mono le_add_self)
  have m₀ (a) (ha : a ∈ s) : x ≤ Z a ⊔ focus R k m D (bar i V (p+t)) :=
    Finset.inf_le ha
  obtain ⟨a,ha⟩ := hs
  have hp' : p.val ≤ 12 := (show p.val ≤ (p+t).val from
    show p ≤ p+t from le_self_add).trans hp
  rw [← color_inf hij paid b hd ⟨a,ha⟩]
  refine mergeMany s Z A ((m₀ a ha).trans (sup_le_sup (l a ha) le_rfl))
    (focus_anti (bar_mono i V le_self_add)) l m₀ ?_ (fun _ _ => inf_le_right) ?_
  · intro u hu
    apply focus_split_for hij room (guards u hu) _ hp'
    rw [Finset.add_sum_erase _ _ hu]
    exact cap
  · intro u hu v hv h
    apply inf_le_of_left_le
    apply focus_anti
    apply paint_mono
    exact add_le_add (Slot.single_le (Finset.mem_erase.mpr ⟨Ne.symm h,hv⟩)) le_rfl

#print axioms color_merge

end Harbater.Window
