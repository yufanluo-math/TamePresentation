module
public import Tame.Gaschutz

@[expose] public section

/-! Padding by two generators gives a uniform lower bound on a generating fibre. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

variable (N : Subgroup G) [N.Normal]
def pad {A : Type u} (a b : A) (x : Fin m → A) : Fin (m+2) → A :=
  Fin.cons a (Fin.cons b x)

lemma span_pad (x : Fin m → G) (a b : G) : span x ≤ span (pad a b x) := by
  rw [span_le]
  intro i
  simpa only [pad,Fin.cons_succ] using mem_span (pad a b x) i.succ.succ

omit [N.Normal] in
lemma pair_contains (a b : N) (h : closure ({a,b} : Set N) = ⊤)
    (H : Subgroup G) (ha : (a:G) ∈ H) (hb : (b:G) ∈ H) : N ≤ H := by
  have e : closure ({a,b} : Set N) ≤ H.comap N.subtype := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ha
    · exact hb
  rw [h] at e
  intro c hc
  exact e (show (⟨c,hc⟩:N) ∈ ⊤ from mem_top _)

lemma padded_lift (x : Fin m → G) (hx : Projects N x)
    (a b : N) (h : closure ({a,b} : Set N) = ⊤) (u : Fin m → N) :
    span (liftTuple N (pad 1 1 x) (pad a b u)) = ⊤ := by
  let y := liftTuple N (pad 1 1 x) (pad a b u)
  apply top_unique
  rw [← projects_sup N (lift_projects N hx u)]
  apply sup_le
  · rw [span_le]
    intro i
    simpa only [y,liftTuple,pad,Fin.cons_succ] using mem_span y i.succ.succ
  · apply pair_contains N a b h
    · simpa only [y,liftTuple,pad,Fin.cons_zero,mul_one] using mem_span y 0
    · simpa only [y,liftTuple,pad,Fin.cons_succ,Fin.cons_zero,mul_one] using
        mem_span y (Fin.succ (0 : Fin (m+1)))

theorem gaschutz_pair [Finite G] (x : Fin (m+2) → G)
    (hx : span x ⊔ N = ⊤) (a b : N) (h : closure ({a,b} : Set N) = ⊤)
    (hr : Group.rank (G ⧸ N) ≤ m) :
    Nat.card N ^ m ≤ Nat.card (GeneratesAbove N x) := by
  obtain ⟨y,hy⟩ := (projects_iff N).mp hr
  have e : span (pad 1 1 y) ⊔ N = ⊤ :=
    top_unique ((projects_sup N hy).symm.le.trans (sup_le_sup (span_pad y 1 1) le_rfl))
  rw [gaschutz N x (pad 1 1 y) hx e]
  let f : (Fin m → N) → GeneratesAbove N (pad 1 1 y) :=
    fun u => ⟨pad a b u,padded_lift N y hy a b h u⟩
  have inj : Injective f := by
    intro u v huv
    funext i
    simpa only [f,pad,Fin.cons_succ] using congrFun (congrArg Subtype.val huv) i.succ.succ
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective f inj

theorem gaschutz_bound [Finite G] (x : Fin m → G)
    (hx : span x ⊔ N = ⊤) (h : ∃ a b : N, closure ({a,b} : Set N) = ⊤)
    (hr : Group.rank (G ⧸ N) + 2 ≤ m) :
    Nat.card N ^ (m-2) ≤ Nat.card (GeneratesAbove N x) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n+2 := ⟨m-2,by omega⟩
  exact gaschutz_pair N x hx a b h (by omega)

end Tame.Lifting

