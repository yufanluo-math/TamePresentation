module
public import Tame.CrownBound

@[expose] public section

/-! Generator tuples and minimal normal subgroups. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

def span (x : Fin m → G) := Subgroup.closure (Set.range x)

lemma mem_span (x : Fin m → G) (i) : x i ∈ span x :=
  Subgroup.subset_closure ⟨i,rfl⟩

lemma map_span {L : Type*} [Group L] (f : G →* L) (x : Fin m → G) :
    (span x).map f = span (f ∘ x) := by
  rw [span,span,MonoidHom.map_closure,Set.range_comp]

theorem rank_le_iff [Finite G] :
    Group.rank G ≤ m ↔ ∃ x : Fin m → G, span x = ⊤ := by
  classical
  constructor
  · intro hm
    obtain ⟨S,hS,h⟩ := Group.rank_spec G
    obtain ⟨e⟩ : Nonempty (S ↪ Fin m) := Function.Embedding.nonempty_of_card_le
      (by simpa [hS] using hm)
    let x := Function.extend e (fun g : S => (g : G)) (fun _ => 1)
    refine ⟨x,top_unique (h.symm.le.trans (Subgroup.closure_mono ?_))⟩
    intro g hg
    exact ⟨e ⟨g,hg⟩,e.injective.extend_apply _ _ _⟩
  · rintro ⟨x,h⟩
    have h' : Subgroup.closure (↑(Finset.univ.image x) : Set G) = ⊤ := by
      simpa [span] using h
    exact (Group.rank_le h').trans (Finset.card_image_le.trans (by simp))

def IsChief (N : Subgroup G) : Prop :=
  N ≠ ⊥ ∧ ∀ A : Subgroup G, A.Normal → A ≤ N → A = ⊥ ∨ A = N

theorem chief_exists [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ IsChief N := by
  obtain ⟨N,⟨hn,ne⟩,h⟩ := exists_minimalFor_of_wellFoundedLT
    (fun N : Subgroup G => N.Normal ∧ N ≠ ⊥) (fun N => Nat.card N) ⟨⊤,inferInstance,top_ne_bot⟩
  refine ⟨N,hn,ne,fun A ha l => ?_⟩
  by_cases e : A = ⊥
  · exact Or.inl e
  exact Or.inr (Subgroup.eq_of_le_of_card_ge l (h ⟨ha,e⟩ (Nat.card_le_card_of_injective (Subgroup.inclusion l) (Subgroup.inclusion_injective l))))

variable (N : Subgroup G) [N.Normal]

def Projects (x : Fin m → G) : Prop := (span x).map (QuotientGroup.mk' N) = ⊤

theorem projects_iff [Finite G] :
    Group.rank (G ⧸ N) ≤ m ↔ ∃ x : Fin m → G, Projects N x := by
  rw [rank_le_iff]
  constructor
  · rintro ⟨y,hy⟩
    choose x hx using fun i => QuotientGroup.mk'_surjective N (y i)
    exact ⟨x,by rw [Projects,map_span,show QuotientGroup.mk' N ∘ x = y from funext hx,hy]⟩
  · rintro ⟨x,h⟩
    exact ⟨_, (map_span _ _).symm.trans h⟩

def liftTuple (x : Fin m → G) (a : Fin m → N) (i : Fin m) := (a i : G) * x i

lemma lift_projects {x : Fin m → G} (hx : Projects N x) (a : Fin m → N) :
    Projects N (liftTuple N x a) := by
  have he : QuotientGroup.mk' N ∘ liftTuple N x a = QuotientGroup.mk' N ∘ x := by
    funext i
    simp only [comp_apply,liftTuple,map_mul]
    rw [show QuotientGroup.mk' N (a i) = 1 from (QuotientGroup.eq_one_iff _).mpr (a i).property,
      one_mul]
  rw [Projects,map_span,he,← map_span]
  exact hx

theorem projects_sup {x : Fin m → G} (h : Projects N x) : span x ⊔ N = ⊤ := by
  have e := congrArg (Subgroup.comap (QuotientGroup.mk' N)) h
  simpa only [Subgroup.comap_map_eq,QuotientGroup.ker_mk',Subgroup.comap_top] using e

end Tame.Lifting
