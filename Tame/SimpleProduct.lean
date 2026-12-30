module
public import Tame.RankInduction

@[expose] public section

/-! A subdirect product criterion for finite powers of a nonabelian simple group. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

def SimplePair : Prop :=
  ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
    ∃ a b : S, Subgroup.closure ({a,b} : Set S) = ⊤

instance inner_normal (S : Type u) [Group S] :
    (MulAut.conj : S →* MulAut S).range.Normal := by
  constructor
  rintro _ ⟨a,rfl⟩ b
  refine ⟨b a, ?_⟩
  apply DFunLike.ext
  intro x
  change b a * x * (b a)⁻¹ = b (a * b.symm x * a⁻¹)
  rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]

def Schreier : Prop :=
  ∀ (S : Type u) [Group S] [Fintype S] [IsSimpleGroup S],
    Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range)

variable {S : Type u} [Group S] [Finite S] [IsSimpleGroup S]

omit [Finite S] in
lemma simple_perfect (h : ¬ IsMulCommutative S) :
    ⁅(⊤ : Subgroup S),(⊤ : Subgroup S)⁆ = ⊤ := by
  rcases (commutator_normal (⊤ : Subgroup S) ⊤).eq_bot_or_eq_top with e|e
  · exact (h ((commutator_eq_bot_iff S).mp e)).elim
  · exact e

omit [Finite S] in
lemma simple_faithful (h : ¬ IsMulCommutative S) :
    Injective (MulAut.conj : S →* MulAut S) := by
  have cz : center S = ⊥ :=
    (show (center S).Normal from inferInstance).eq_bot_or_eq_top.resolve_right
      (fun e => h (center_eq_top_iff.mp e))
  intro a b he
  apply mul_inv_eq_one.mp
  apply (center S).eq_bot_iff_forall.mp cz
  apply mem_center_iff.mpr
  intro g
  have e : MulAut.conj (a * b⁻¹) g = g := by rw [map_mul,map_inv,he,mul_inv_cancel]; rfl
  exact (mul_inv_eq_iff_eq_mul.mp e).symm

variable [Finite G]

omit [Finite S] [IsSimpleGroup S] [Finite G] in
lemma kernel_card (f : G →* S) (hf : Surjective f) :
    Nat.card G = Nat.card S * Nat.card f.ker := by
  rw [card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]

lemma kernel_image (f g : G →* S) (hf : Surjective f) (hg : Surjective g)
    (hne : f.ker ≠ g.ker) : g.ker.map f = ⊤ := by
  rcases (Subgroup.Normal.map (inferInstance : g.ker.Normal) f hf).eq_bot_or_eq_top with e|e
  · have le : g.ker ≤ f.ker := by
      intro a ha
      have hm : f a ∈ g.ker.map f := ⟨a,ha,rfl⟩
      rw [e,mem_bot] at hm
      exact hm
    have eq := (kernel_card f hf).symm.trans (kernel_card g hg)
    exact (hne (Subgroup.eq_of_le_of_card_ge le
      (Nat.le_of_mul_le_mul_left eq.le Nat.card_pos)).symm).elim
  · exact e

omit [Finite S] [Finite G] in
lemma full_intersection (h : ¬ IsMulCommutative S) (f : G →* S)
    {A B : Subgroup G} [A.Normal] [B.Normal] (ha : A.map f = ⊤) (hb : B.map f = ⊤) :
    (A ⊓ B).map f = ⊤ := by
  apply top_unique
  have e := Subgroup.map_commutator A B f
  rw [ha,hb,simple_perfect h] at e
  exact e.symm.le.trans (map_mono (commutator_le_inf A B))

variable {Ω : Type u} (π : Ω → G →* S)

def vanishing (F : Finset Ω) : Subgroup G := ⨅ i ∈ F, (π i).ker

omit [Finite S] [IsSimpleGroup S] [Finite G] in
lemma vanishing_mem (F : Finset Ω) (g : G) :
    g ∈ vanishing π F ↔ ∀ i ∈ F, π i g = 1 := by
  simp only [vanishing,Subgroup.mem_iInf,MonoidHom.mem_ker]

instance vanishing_normal (F : Finset Ω) : (vanishing π F).Normal := by
  constructor
  intro a ha b
  rw [vanishing_mem] at ha ⊢
  intro i hi
  rw [map_mul,map_mul,map_inv,ha i hi,mul_one,mul_inv_cancel]

theorem simultaneous (h : ¬ IsMulCommutative S)
    (hp : ∀ i, Surjective (π i)) (hk : Injective (fun i => (π i).ker))
    (i : Ω) (F : Finset Ω) (hi : i ∉ F) : (vanishing π F).map (π i) = ⊤ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have e : vanishing π ∅ = ⊤ := by ext; simp [vanishing_mem]
    rw [e,Subgroup.map_top,MonoidHom.range_eq_top.mpr (hp i)]
  | @insert j F _ ih =>
    have e : vanishing π (insert j F) = (π j).ker ⊓ vanishing π F := by
      ext; simp [vanishing_mem]
    simp only [Finset.mem_insert,not_or] at hi
    rw [e]
    exact full_intersection h _ (kernel_image _ _ (hp i) (hp j) (mt (@hk i j) hi.1)) (ih hi.2)

theorem simple_product [Finite Ω] (h : ¬ IsMulCommutative S)
    (hp : ∀ i, Surjective (π i)) (hk : Injective (fun i => (π i).ker)) :
    Surjective (fun a i => π i a) := by
  classical
  let _ := Fintype.ofFinite Ω
  intro w
  have claim (F : Finset Ω) : ∃ a : G, ∀ i ∈ F, π i a = w i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert i F hi ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb,hc⟩ := (show w i * (π i a)⁻¹ ∈ (vanishing π F).map (π i) by
        rw [simultaneous π h hp hk i F hi]; exact mem_top _)
      refine ⟨b*a,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hF
      · rw [map_mul,hc,inv_mul_cancel_right]
      · rw [map_mul,(vanishing_mem π F b).mp hb j hF,one_mul,ha j hF]
  obtain ⟨a,ha⟩ := claim Finset.univ
  exact ⟨a,funext fun i => ha i (Finset.mem_univ i)⟩

end Tame.Lifting
