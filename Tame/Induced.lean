module
public import Tame.RankInduction

@[expose] public section

/-! Coinduction on a finite transitive set. The construction is injective
on cocycles, before passing to cohomology. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
structure Transversal (G Ω : Type u) [Group G] [MulAction G Ω] where
  pt : Ω
  rep : Ω → G
  fixes : rep pt = 1
  move (i) : rep i • pt = i

namespace Transversal
variable {Ω : Type u} [MulAction G Ω] (t : Transversal G Ω)

abbrev stab := stabilizer G t.pt

def loop (g : G) (i : Ω) : t.stab := ⟨(t.rep i)⁻¹ * g * t.rep (g⁻¹ • i),by
  rw [mem_stabilizer_iff,mul_smul,t.move,mul_smul,smul_inv_smul,
    inv_smul_eq_iff]
  exact (t.move i).symm⟩

lemma loop_mul (g h : G) (i) :
    t.loop (g*h) i = t.loop g i * t.loop h (g⁻¹ • i) := by
  apply Subtype.ext
  simp only [loop,Subtype.coe_mk,coe_mul,mul_inv_rev,mul_smul]
  group

@[simp] lemma loop_stab (g : t.stab) : t.loop (g : G) t.pt = g := by
  have a := mem_stabilizer_iff.mp (t.stab.inv_mem g.property)
  apply Subtype.ext
  simp only [loop,a,t.fixes,inv_one,one_mul,mul_one]

@[simp] lemma loop_one (i) : t.loop 1 i = 1 := by
  apply Subtype.ext
  simp [loop]

lemma loop_rep (i) : t.loop (t.rep i) i = 1 := by
  have h : (t.rep i)⁻¹ • i = t.pt := by
    simpa using (congrArg (fun j => (t.rep i)⁻¹ • j) (t.move i)).symm
  apply Subtype.ext
  simp [loop,h,t.fixes]

variable {A : Type u} [Group A] (ρ : t.stab →* MulAut A)

def translate (g : G) (a : Ω → A) (i : Ω) :=
  ρ (t.loop g i) (a (g⁻¹ • i))

lemma translate_mul (g h : G) (a) :
    t.translate ρ (g*h) a = t.translate ρ g (t.translate ρ h a) := by
  funext i
  simp only [translate,loop_mul,map_mul,MulAut.mul_apply,mul_inv_rev,mul_smul]

@[simp] lemma translate_one (a) : t.translate ρ 1 a = a := by
  funext i
  simp [translate]

def coinduce : G →* MulAut (Ω → A) where
  toFun g :=
    { toFun := t.translate ρ g
      invFun := t.translate ρ g⁻¹
      left_inv x := by rw [← translate_mul,inv_mul_cancel,translate_one]
      right_inv x := by rw [← translate_mul,mul_inv_cancel,translate_one]
      map_mul' x y := by funext i; simp [translate] }
  map_one' := DFunLike.ext _ _ (fun x => t.translate_one ρ x)
  map_mul' g h := DFunLike.ext _ _ (fun x => t.translate_mul ρ g h x)

def induce (c : Z1 ρ) : Z1 (t.coinduce ρ) :=
  ⟨fun g i => c.val (t.loop g i),fun g h => by
    funext i
    dsimp only
    rw [loop_mul,c.property]
    rfl⟩

theorem induce_injective : Injective (t.induce ρ) := by
  intro a b h
  apply Subtype.ext
  funext g
  have hh := congrFun (congrFun (congrArg Subtype.val h) (g:G)) t.pt
  change a.val (t.loop (g : G) t.pt) = b.val (t.loop (g : G) t.pt) at hh
  simpa only [loop_stab] using hh

theorem subgroup_bound [Finite G] [Finite Ω] {c : ℝ} (h : LogBound G c) :
    LogBound t.stab (c * Nat.card Ω) := by
  intro B _ _ r
  have e := h (Ω → B) (t.coinduce r)
  rw [Nat.card_fun,Nat.cast_pow,Real.log_pow] at e
  have : Nonempty (Z1 r) := ⟨⟨fun _ => 1,fun _ _ => by simp⟩⟩
  have p : 0 < (Nat.card (Z1 r) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have le := Nat.card_le_card_of_injective _ (t.induce_injective r)
  exact (Real.log_le_log p (Nat.cast_le.mpr le)).trans (e.trans_eq (by ring))

end Transversal

end Tame.Lifting
