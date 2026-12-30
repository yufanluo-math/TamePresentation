module
public import Tame.Column

@[expose] public section

/-! Local indistinguishability in a row of a finite table. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv
namespace Tame.Table.Packet
open Tame.Dyadic
noncomputable section
variable {t : Table} {ξ : ℝ} (s : Packet t ξ) {N l : ℕ}

abbrev Columns (t : Table) (N l : ℕ) := Fin N × Positions l → t.Λ

def column (i : t.I) (p : s.P N l) : Columns t N l :=
  fun a => value (p.1 a).1.1 i

theorem column_ratio (i j : t.I) :
    (s.column (N := N) (l := l) i) * (s.column j)⁻¹ = ratios i j := rfl

variable {s}

theorem key_of_old {g : t.Γ} {p r : s.P N l} (he : s.old g p = s.old g r) :
    keyLetters p = keyLetters r := by
  obtain ⟨h,h'⟩ := Prod.mk.inj he
  refine Prod.ext (funext fun a => ?_) h'
  exact congrArg (fun a : t.B s.d s.k => a.2) (s.labelEquiv.injective (congrFun h a))

theorem ratio_of_old {g : t.Γ} {i j : t.I} (hij : g i = g j)
    {p r : s.P N l} (he : s.old g p = s.old g r) :
    s.column i p * (s.column j p)⁻¹ = s.column i r * (s.column j r)⁻¹ := by
  funext a
  have hl : q g (p.1 a).1 = q g (r.1 a).1 :=
    s.labelEquiv.injective (congrFun (Prod.mk.inj he).1 a)
  have hx := ratio_label g hij (p.1 a).1
  have hy := ratio_label g hij (r.1 a).1
  dsimp only at hx hy
  rw [hl] at hx
  exact hx.symm.trans hy

variable {X Z : Type*} [Flags X] (m : Meter X)
  {p : Reg (s.P N l)} {z : Reg Z} (d : Disjoint p.bits z.bits) (e : Columns t N l →* Perm Z)

def localRead (g : t.Γ) (i : t.I) : X :=
  m.read (Column.extend (p.prod z d) e (s.old g) (s.column i))

theorem local_eq {g : t.Γ} {i j : t.I} (h : g i = g j) :
    localRead m d e g i = localRead m d e g j :=
  Column.same_partition m (p.prod z d) e _ _ _ (fun _ _ he => ratio_of_old h he)
    ((old_balanced g p.balanced).prod z.balanced (Switch.depends p _) z.dep
      (Finset.disjoint_coe.mpr d))

theorem local_width (g : t.Γ) (hg : Nat.card (Set.range g) ≤ t.m) :
    Nat.card (Set.range (localRead m d e g)) ≤ t.m := by
  classical
  let k : t.I → Set.range g := Set.rangeFactorization g
  have hk : Function.Surjective k := Set.rangeFactorization_surjective
  let lift := Function.surjInv hk
  let l (x : Set.range g) : Set.range (localRead m d e g) :=
    Set.rangeFactorization (localRead m d e g) (lift x)
  refine (Nat.card_le_card_of_surjective l ?_).trans hg
  rintro ⟨_,i,rfl⟩
  refine ⟨k i,Subtype.ext (local_eq m d e (g := g) (i := lift (k i)) (j := i) ?_)⟩
  exact congrArg Subtype.val (Function.surjInv_eq hk (k i))

end
end Tame.Table.Packet
