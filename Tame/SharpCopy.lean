module
public import Tame.ColumnAction

@[expose] public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv Real
namespace Tame.Column
open Tame.Switch
noncomputable section

/-- Independent copies of the entire tape register. The chosen gates
work for every balanced reading of that register at once. -/
theorem clone {B : Type*} (p : Reg B) :
    ∃ (q : ℕ → Reg B) (g : ℕ → Gate),
      Pairwise (fun i j => Disjoint ((q i).bits : Set ℕ) (q j).bits) ∧
      ∀ j i, q j (g j i) = p i := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ℕ × ℕ)
  let f (j : ℕ) : ℕ ↪ ℕ := ⟨fun k => e (j,k), fun a b h => (Prod.mk.inj (he h)).2⟩
  let q j := p.rename (f j)
  choose g hg using fun j => (q j).balanced.exists_gate p.balanced
  refine ⟨q,g,?_,hg⟩
  intro i j ne
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hy
  exact ne (Prod.mk.inj (he hb.symm)).1

theorem clone_on {B A X : Type*} [Flags X] (m : Meter X) {p q : Reg B} {g : Gate}
    (h : ∀ i, q (g i) = p i) (a : B → A) (ha : Balanced (fun i => a (p i))) (r : ℝ) :
    m.Ch q.bits (m.act g (dil r (m.read (fun i => a (p i))))) := by
  have hb : Balanced (fun i => a (q i)) := q.balanced.map_of_balanced a p.balanced ha
  have k := m.act_read g ha hb (by intro i j; rw [h i,h j])
  rw [act_scale,k]
  exact (m.ch_read hb (depends q a)).dil _

end
end Tame.Column

