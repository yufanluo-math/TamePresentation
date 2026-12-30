module
public import Harbater.Free

@[expose] public noncomputable section
namespace Harbater.Relations
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Tame Function Subgroup ProfiniteGrp.ProfiniteCompletion
variable {d r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem desc {F J L : Type*} [Group F] [Group J] [Group L]
    [TopologicalSpace F] [TopologicalSpace J] [TopologicalSpace L] [CompactSpace F] [T2Space J]
    {π : F →* J} (hc : Continuous π) (hs : Surjective π)
    (f : F →* L) (hf : Continuous f) (hk : π.ker ≤ f.ker) :
    ∃ g : J →* L, Continuous g ∧ ∀ x, g (π x) = f x := by
  let g := π.liftOfSurjective hs ⟨f,hk⟩
  have he (x : F) : g (π x) = f x :=
    π.liftOfRightInverse_comp_apply (surjInv hs) (rightInverse_surjInv hs) ⟨f,hk⟩ x
  refine ⟨g,(hc.isClosedMap.isQuotientMap hc hs).continuous_iff.mpr ?_,he⟩
  rwa [show g ∘ π = (f : F → L) from funext he]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem relation_lower (h : Presents G d r) (C : Type) [CommGroup C] [Finite C] [Nontrivial C]
    (kill : ∀ f : G →* C, IsOpen (f.ker : Set G) → ∀ x, f x = 1) : d ≤ r := by
  obtain ⟨π,hc,hs,t,ht⟩ := h
  let : TopologicalSpace C := ⊥
  let : DiscreteTopology C := ⟨rfl⟩
  choose f cf bf using (fun x : Fin d → C => universal x)
  let a (x : Fin d → C) (i : Fin r) := f x (t i)
  have inj : Injective a := by
    intro x y hxy
    let g := f x / f y
    have cg : Continuous g := (cf x).div' (cf y)
    have hker : π.ker ≤ g.ker := by
      rw [← ht]
      refine topologicalClosure_minimal _ (normalClosure_le_normal ?_) (isClosed_eq cg continuous_const)
      rintro _ ⟨i,rfl⟩
      exact div_eq_one.mpr (congrFun hxy i)
    obtain ⟨p,cp,hp⟩ := desc hc hs g cg hker
    have hz := kill p (cp.isOpen_preimage _ (isOpen_discrete {1}))
    funext i
    have he := hz (π (basis d i))
    rw [hp] at he
    change f x (basis d i) / f y (basis d i) = 1 at he
    rwa [bf,bf,div_eq_one] at he
  have := Fintype.ofFinite C
  have le := Nat.card_le_card_of_injective a inj
  apply (pow_le_pow_iff_right₀ (Finite.one_lt_card (α := C))).mp
  simpa [Nat.card_eq_fintype_card] using le

#print axioms relation_lower

end Harbater.Relations
