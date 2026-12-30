module
public import Harbater.Ample
public import Harbater.Concentration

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

lemma color_bound_for (E : Level) (n : ℕ) (c : Paint E) (a : ℝ) (hc : Below c.val a) (k : ℕ) :
    (ink E n c.val).decayNorm (1/4) k ≤
      ∑ g : E.G, a * (ink E n (fleck g 1).val).decayNorm (1/4) k := by
  have e : c.val = ∑ g : E.G, c.val g • (fleck g 1).val := by
    funext l
    rw [Finset.sum_apply]
    simp [Pi.smul_apply,fleck_val]
  have h (g : E.G) : ((ink E n (fleck g 1).val).toProfile).HasDecay (1/4) :=
    (ink E n _).smooth.hasDecay (by norm_num)
  conv_lhs => rw [e,map_sum,Seam.toProfile_sum]
  simp only [map_smul,Seam.toProfile_smul]
  refine (Profile.HasDecay.norm_sum (fun g _ => (h g).smul (c.val g)) k).trans ?_
  refine Finset.sum_le_sum fun g _ => ((h g).norm_smul (c.val g) k).trans ?_
  rw [abs_of_nonneg (show 0 ≤ c.val g from c.prop g)]
  exact mul_le_mul_of_nonneg_right (hc g) (Profile.decayNorm_nonneg ..)

lemma color_margin_for (E : Level) (n : ℕ) (b : ℝ) :
    ∃ A : ℝ, ∀ c : Paint E, Below c.val b → ∀ i j : Bool, i ≠ j →
      ∀ d, isRoom d i j A → (d - (paint i j n c).val).Wide := by
  obtain ⟨k,M,hM,h⟩ := Seam.exists_allowance_le E
  let a := M * ∑ g : E.G, b * (ink E n (fleck g 1).val).decayNorm (1/4) k
  refine ⟨a + max (ink E n (fun _ => b)).mu (ink E n (fun _ => b)).nu,?_⟩
  intro c hc i j hij d hd
  obtain ⟨u,v,huv,hu,hv⟩ := h _ (ink_level E n c.val)
  have ce := mul_le_mul_of_nonneg_left (color_bound_for E n c b hc k) hM.le
  have l : (ink E n c.val).toProfile ≤ (ink E n (fun _ => b)).toProfile := ink_mono E n hc
  refine enough hij (ink E n c.val) huv
    (add_le_add (hu.trans ce) ((Profile.mu_mono l).trans (le_max_left ..)))
    (add_le_add (hv.trans ce) ((Profile.nu_mono l).trans (le_max_right ..))) hd

def RoomFor (D : Pole × Pole) (i j : Bool) (E : Level) (n : ℕ) (V : Cut Pole) (B : ℝ) : Prop :=
  ∀ a : Paint E, Below a.val B → ∀ u : Cut ℝ, u.val ≤ 12 →
    (picture D - (bar i V u).val - (paint i j n a).val).Wide

lemma focus_split_for {B : ℝ} (hij : i ≠ j) (room : RoomFor D i j E n V B)
    (h : IsGuard (film R k m) [paint i j n c,paint i j n d] (bar i V t))
    (h1 : Below (c+d+b).val B) (hp : p.val ≤ 12) :
    focus R k m D (paint i j n b) ⊓ focus R k m D (bar i V (p+t)) ≤
      focus R k m D (paint i j n (c+b)) ⊔
      (focus R k m D (paint i j n (d+b)) ⊓ focus R k m D (bar i V p)) := by
  let B := paint i j n b + bar i V p
  have w : (picture D - B.val - (paint i j n c).val - (paint i j n d).val).Wide := by
    have u := room _ h1 p hp
    rw [map_add,map_add] at u
    change (picture D - ((paint i j n b).val + (bar i V p).val) - _ - _).Wide
    convert u using 1
    change _ = picture D - _ - ((paint i j n c).val + (paint i j n d).val + (paint i j n b).val)
    abel
  have f := film_good R k m
  have a := Slot.inc_guard h B (picture D) (pos_vanish f w (by decide : (0:ℤ) < 1))
  have emp (v : Cut ℝ) (e : Paint E) :
      focus R k m D (paint i j n e) ⊓ focus R k m D (bar i V v) =
        focus R k m D (paint i j n e + bar i V v) := focus_pin hij n e (bars V v)
  rw [emp,emp,map_add (bar i V),
    show paint i j n b + (bar i V p + bar i V t) = bar i V t + B by unfold B; ac_rfl,
    map_add (paint i j n),map_add (paint i j n),add_assoc (paint i j n d)]
  refine le_trans ((view R k m D).monotone a) ?_
  rw [(view R k m D).map_sup]
  apply sup_le_sup _ le_rfl
  exact focus_anti (by unfold B; rw [← add_assoc]; exact le_add_of_nonneg_right bot_le)

lemma ample_for (hij : i ≠ j) (E : Level) (n : ℕ) (V : Cut Pole) (B : ℝ) :
    ∃ x : Cut ℝ, ∀ (a b : Bool) (D : Pole × Pole), padBox a b x ≤ D →
      RoomFor D i j E n V B := by
  obtain ⟨M,hM⟩ := color_margin_for E n B
  let x := clipR (M + 12*V.val.width)
  refine ⟨x,?_⟩
  intro a b D hD c hc u hu
  apply hM _ hc i j hij
  have w (l : Bool) : M ≤ (picture D - (bar i V u).val).width l := by
    have wa := Twist.width_mono (pic_mono hD) l
    rw [pad_width] at wa
    have wv := Pole.width_nonneg V.prop
    have wx : M + 12*V.val.width ≤ x.val := le_max_right ..
    rw [Twist.width_sub,Pi.sub_apply,bar_width]
    split
    · linarith [mul_le_mul_of_nonneg_right hu wv]
    · linarith
  exact ⟨by simp [picture,bar_seam],w i,w j⟩


#print axioms ample_for
#print axioms focus_split_for

end Harbater.Window
