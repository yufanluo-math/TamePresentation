module
public import Tame.Array
public import Tame.Correction

@[expose] public section

/-! Identification of the local systems for different embeddings and branches
using the same labels on every fibre. -/

namespace Tame.Array
variable {X Z R A Y : Type*}

def renameBody (e : X ≃ X) : Equiv.Perm (Body X Z A Y) :=
  (Equiv.piCongrRight fun _ => e.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)

def rename (e : X ≃ X) : Equiv.Perm (Full X Z A Y) :=
  (renameBody e).prodCongr (Equiv.refl _)

theorem before_rename (e : X ≃ X) (q r : X → Z) (h : ∀ x, r (e x) = q x)
    (p : Body X Z A Y) : before r (renameBody e p) = before q p :=
  Prod.ext (funext fun i => h (p.1 i).1) rfl

variable [DecidableEq Y]

theorem after_rename (e : X ≃ X) (q r : X → Z) (h : ∀ x, r (e x) = q x)
    (p : Full X Z A Y) : after r (rename e p) = after q p := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) rfl
  change (if i.2 = p.2 then (p.1.1 i).2 else r (e (p.1.1 i).1)) = _
  rw [h]
  rfl

omit [DecidableEq Y] in
theorem extra_rename [AddCommGroup Z] (e : X ≃ X) (s u : X ≃ Z × R)
    (h : ∀ x, u (e x) = s x) (p : Body X Z A Y) :
    extra u (renameBody e p) = extra s p := by
  funext i
  change ((u (e (p.1 i).1)).2, (p.1 i).2 + (u (e (p.1 i).1)).1) = _
  rw [h]
  rfl

theorem gate_rename [DecidableEq A] (a : A) (e f g : Equiv.Perm X)
    (h : ∀ x, g (e x) = e (f x)) (p : Full X Z A Y) :
    gate a g (rename e p) = rename e (gate a f p) := by
  refine Prod.ext (Prod.ext (funext fun i => Prod.ext ?_ rfl) rfl) rfl
  change (if i = (a,p.2) then g (e (p.1.1 i).1) else e (p.1.1 i).1) =
    e (if i = (a,p.2) then f (p.1.1 i).1 else (p.1.1 i).1)
  split
  · exact h _
  · rfl

end Tame.Array

namespace Tame.Table
open Tame.Dyadic Tame.Array
noncomputable section
variable {t : Table} {d : Shape} {k : ℕ} {A Y Z : Type}

def relabel (g c g' c' : t.Γ) : Equiv.Perm (t.X d k) :=
  (identify (entryPartition g) (entryPartition g') c c').prodCongr (Equiv.refl _)

theorem relabel_coords (g c g' c' : t.Γ) (x : t.X d k) :
    coordinates g' c' (relabel g c g' c' x) = coordinates g c x := by
  have h : numbering (entryPartition g') c' (relabel g c g' c' x).1 =
      numbering (entryPartition g) c x.1 :=
    (numbering (entryPartition g') c').apply_symm_apply _
  change (((numbering (entryPartition g') c' (relabel g c g' c' x).1).1,x.2),
    (numbering (entryPartition g') c' (relabel g c g' c' x).1).2) = _
  rw [h]
  rfl

theorem relabel_q {g c g' c' : t.Γ} (hc : c ∈ entryPartition g)
    (hc' : c' ∈ entryPartition g') (x : t.X d k) :
    q g' (relabel g c g' c' x) = q g x := by
  rw [← coordinates_fst hc', relabel_coords, coordinates_fst hc]

theorem relabel_clock (g c g' c' : t.Γ) (x : t.X d k) :
    act c' 1 (relabel g c g' c' x) = relabel g c g' c' (act c 1 x) :=
  Prod.ext (identify_tick _ _ _ _ x.1).symm rfl

/-- In the variables obtained by applying the local gate, the clock move
is the transition from the local to the global branch. -/
def delta (i j : t.I) (f : Mask t.H) (u σ : t.J) := (t.gate i j f u)⁻¹ * t.row σ

theorem branch [DecidableEq A] [DecidableEq Y] (a : A) (i j : t.I) (f : Mask t.H)
    (u σ : t.J) (p : Full (t.X d k) Z A Y) :
    Array.gate a (act (delta i j f u σ) 1) (Array.gate a (act (t.gate i j f u) 0) p) =
    Array.gate a (act (t.row σ) 1) p := by
  rw [gate_mul]
  have h : ((act (t.gate i j f u) 0).trans (act (delta i j f u σ) 1) :
      Equiv.Perm (t.X d k)) = act (t.row σ) 1 := by
    ext x : 1
    rw [Equiv.trans_apply, act_mul, delta, mul_inv_cancel_left, zero_add]
  rw [h]

end
end Tame.Table
