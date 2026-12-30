module
public import Tame.Array

@[expose] public section

/-! One extra letter per array recovers the replaced reading. -/

namespace Tame.Array

variable {X Z A Y : Type*} [DecidableEq Y]

def both (q : X → Z) (p : Full X Z A Y) :=
  ((before q p.1,p.2),fun a : A => (p.1.1 (a,p.2)).2)

def overwrite (z : (Main Z A Y × Y) × (A → Z)) : Main Z A Y × Y :=
  ((fun i => if i.2 = z.1.2 then z.2 i.1 else z.1.1.1 i, z.1.1.2),z.1.2)

theorem overwrite_both (q : X → Z) (p : Full X Z A Y) :
    overwrite (both q p) = after q p := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) rfl
  rcases i with ⟨a,y⟩
  by_cases h : y = p.2 <;> simp [overwrite, both, after, before, h]

theorem recover_both (q : X → Z) (p r : Full X Z A Y) (h : both q p = both q r) :
    after q p = after q r ∧ (before q p.1,p.2) = (before q r.1,r.2) := by
  rw [← overwrite_both, ← overwrite_both q r, h]
  exact ⟨rfl, congrArg Prod.fst h⟩

end Tame.Array
