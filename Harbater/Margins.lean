module
public import Harbater.Palette

@[expose] public noncomputable section
namespace Harbater.Window
open Tame Real
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.SharedCat BSD.P2
open scoped Classical Cut
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {E : Level} {n : ℕ} {S : Support} {i j : Bool}

open _root_.CategoryTheory CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable {D : Type*} [Category* D] [Abelian D] {R : ChDiagram Board D}

def isRoom (d : Board) (i j : Bool) (t : ℝ) : Prop :=
  d.seam i j = 0 ∧ t ≤ d.width i ∧ t ≤ d.width j

lemma enough (hij : i ≠ j) (s : Seam) {u v t : ℝ} {d : Board}
    (h : Allowance s u v) (hx : u + s.mu ≤ t) (hy : v + s.nu ≤ t)
    (hd : isRoom d i j t) : (d - Twist.pair i j s).Wide := by
  apply pair_wide hij (a := u) (b := v)
  · simpa [hij,hd.1] using h.neg
  · rw [Twist.width_sub, Pi.sub_apply, width_i hij]
    exact le_sub_iff_add_le.mpr (hx.trans hd.2.1)
  · rw [Twist.width_sub,Pi.sub_apply,width_j hij]
    exact le_sub_iff_add_le.mpr (hy.trans hd.2.2)

lemma plain_bound (E F : Level) (hn : 0 < n) (r : Cut ℝ) (hr : r ≤ 1) (k : ℕ) :
    (r.val • ink E n 1).AtLevel F ∧
    (r.val • ink E n 1).decayNorm (1/4) k ≤ C k * exp n ∧
    (r.val • ink E n 1).mu ≤ kstar n ∧ (r.val • ink E n 1).nu ≤ kstar n := by
  have hr' : r.val ≤ 1 := hr
  have pos := r.prop
  refine ⟨(plain_level E n F).smul _,?_,?_,?_⟩
  · rw [Seam.toProfile_smul]
    refine (((ink E n 1).smooth.hasDecay (by norm_num : (1:ℝ)/4 ≤ 1/2)).norm_smul _ k).trans ?_
    rw [abs_of_nonneg pos]
    exact (mul_le_of_le_one_left (Profile.decayNorm_nonneg ..) hr').trans (plain_decayNorm E n hn k)
  · rw [Seam.toProfile_smul,Profile.mu_smul,mu E n hn]
    exact (mul_le_of_le_one_left (by norm_num) hr').trans (kstar_ge _)
  · rw [Seam.toProfile_smul,Profile.nu_smul]
    refine (mul_le_mul_of_nonneg_left (nu E n hn) pos).trans ?_
    exact mul_le_of_le_one_left (kstar_pos _).le hr'

/-- An absolute margin. Both the level and the interpolating parameter are uniform. -/
def PlainMargin (A : ℝ) : Prop :=
  ∀ (E : Level) (n : ℕ), 0 < n → ∀ r : Cut ℝ, r ≤ 1 → ∀ i j : Bool, i ≠ j →
    ∀ d, isRoom d i j (A * exp n) → (d - (ribbon i j n E r).val).Wide

lemma plain_margin : ∃ A : ℝ, 1 ≤ A ∧ PlainMargin A := by
  let F : Level := Classical.ofNonempty
  obtain ⟨k,M,hM,h⟩ := Seam.exists_allowance_le F
  let A := M * C k + 4 * exp 4
  have hc := C_nn k
  have hh := one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 4)
  refine ⟨A,by unfold A; nlinarith,?_⟩
  intro E n hn r hr i j hij d hd
  obtain ⟨l,b,x,y⟩ := plain_bound E F hn r hr k
  obtain ⟨u,v,huv,hu,hv⟩ := h _ l
  rw [ribbon_val]
  have e : A * exp n = M * (C k * exp n) + kstar n := by unfold A kstar; rw [exp_add]; ring
  exact enough hij _ huv
    ((add_le_add (hu.trans (mul_le_mul_of_nonneg_left b hM.le)) x).trans_eq e.symm)
    ((add_le_add (hv.trans (mul_le_mul_of_nonneg_left b hM.le)) y).trans_eq e.symm) hd

lemma color_bound (E : Level) (n : ℕ) (c : Paint E) (hc : Below c.val 1) (k : ℕ) :
    (ink E n c.val).decayNorm (1/4) k ≤
      ∑ g : E.G, (ink E n (fleck g 1).val).decayNorm (1/4) k := by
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
  exact mul_le_of_le_one_left (Profile.decayNorm_nonneg ..) (hc _)

/-- For local calculations a margin depending on the finite level suffices. -/
def ColorMargin (E : Level) (n : ℕ) (A : ℝ) : Prop :=
  ∀ c : Paint E, Below c.val 1 → ∀ i j : Bool, i ≠ j → ∀ d, isRoom d i j A →
    (d - (paint i j n c).val).Wide

lemma color_margin (E : Level) (n : ℕ) : ∃ A, ColorMargin E n A := by
  obtain ⟨k,M,hM,h⟩ := Seam.exists_allowance_le E
  let a := M * ∑ g : E.G, (ink E n (fleck g 1).val).decayNorm (1/4) k
  refine ⟨a + max (ink E n 1).mu (ink E n 1).nu,?_⟩
  intro c hc i j hij d hd
  obtain ⟨u,v,huv,hu,hv⟩ := h _ (ink_level E n c.val)
  have b := mul_le_mul_of_nonneg_left (color_bound E n c hc k) hM.le
  have l : (ink E n c.val).toProfile ≤ (ink E n 1).toProfile := ink_mono E n hc
  refine enough hij (ink E n c.val) huv
    (add_le_add (hu.trans b) ((Profile.mu_mono l).trans (le_max_left ..)))
    (add_le_add (hv.trans b) ((Profile.nu_mono l).trans (le_max_right ..))) hd

#print axioms plain_margin
#print axioms color_margin

end Harbater.Window
