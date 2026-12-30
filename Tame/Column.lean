module
public import Tame.PacketMean
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

/-! A fresh independent alphabet admitting a faithful action. It can
always be taken to have the joint symbol alphabet as a direct factor. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv
namespace Tame
namespace Column
noncomputable section
variable {G P Z A : Type*} [Group G]

theorem faithful [Finite G] [Finite Z] (h : Nat.card G ≤ Nat.card Z) :
    ∃ e : G →* Perm Z, Function.Injective e := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite Z
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (α := G) (β := Z) (by simpa only [Nat.card_eq_fintype_card] using h)
  refine ⟨(Perm.viaEmbeddingHom ι).comp (MulAction.toPermHom G G),
    (Perm.viaEmbeddingHom_injective ι).comp ?_⟩
  intro x y hxy
  have h' : x * 1 = y * 1 := DFunLike.congr_fun hxy 1
  simpa using h'

theorem fresh (G : Type*) [Group G] [Finite G] (N l : ℕ) (I : Finset ℕ) :
    ∃ (k : ℕ) (z : Reg (Table.Packet.Joint N l × Positions k))
      (e : G →* Perm (Table.Packet.Joint N l × Positions k)),
      Disjoint I z.bits ∧ Function.Injective e ∧ Even (Nat.card (Positions k)) ∧
      8 ≤ Nat.card (Table.Packet.Joint N l × Positions k) := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (max 8 (Nat.card G)) (by decide : 1 < (2:ℕ))
  let k := a+1
  have hk : max 8 (Nat.card G) ≤ 2^k := by
    exact ha.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hc : Nat.card (Table.Packet.Joint N l × Positions k) = 2^(l*N+k) := by
    rw [Nat.card_prod,Nat.card_fun,positions_card,positions_card,Nat.card_fin,← pow_mul,← pow_add]
  have hd : max 8 (Nat.card G) ≤ Nat.card (Table.Packet.Joint N l × Positions k) := by
    rw [hc]
    exact hk.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  obtain ⟨z,hz⟩ := Reg.exists_disjoint hc I
  obtain ⟨e,he⟩ := faithful (le_trans (le_max_right _ _) hd)
  refine ⟨k,z,e,hz.symm,he,?_,le_trans (le_max_left _ _) hd⟩
  rw [positions_card,show k = _ from rfl,pow_succ,mul_two]
  exact ⟨_,rfl⟩

variable {X : Type*} [Flags X] (m : Meter X) (q : Reg (P × Z))
  (e : G →* Perm Z)

def extend (a : P → A) (b : P → G) (i : TapeBits) :=
  (a (q i).1,e (b (q i).1) (q i).2)

theorem extend_balanced (a : P → A) (b : P → G)
    (ha : Balanced (fun i => (a (q i).1,(q i).2))) : Balanced (extend q e a b) := by
  have h := ha.gate (Switch.turn q (e ∘ b))
  simp only [Switch.turn_apply,Function.comp_apply] at h
  exact h

theorem same_partition (a : P → A) (b c : P → G)
    (h : ∀ x y, a x = a y → b x * (c x)⁻¹ = b y * (c y)⁻¹)
    (ha : Balanced (fun i => (a (q i).1,(q i).2))) :
    m.read (extend q e a b) = m.read (extend q e a c) := by
  apply m.read_congr (extend_balanced q e a b ha) (extend_balanced q e a c ha)
  intro i j
  simp only [extend,Prod.mk.injEq]
  apply and_congr_right
  intro hxy
  have hl (x : P) (z : Z) : e (b x) z = e (b x * (c x)⁻¹) (e (c x) z) := by
    rw [map_mul,map_inv,Perm.mul_apply,← Perm.mul_apply (e (c x))⁻¹,inv_mul_cancel,Perm.one_apply]
  rw [hl _ (q i).2,hl _ (q j).2,h _ _ hxy,(e _).injective.eq_iff]

end
end Column
end Tame
