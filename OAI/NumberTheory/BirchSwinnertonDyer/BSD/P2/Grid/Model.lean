/- Adapted for Lean 4.36.0 by the TamePresentation project. See THIRD-PARTY.md. -/
module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Roof
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory in
local instance {C : Type*} [Category* C] {X : C} : Coe (CategoryTheory.End X) (X ⟶ X) :=
  ⟨CategoryTheory.End.asHom⟩
open CategoryTheory in
local instance {C : Type*} [Category* C] {X : C} : CoeTail (X ⟶ X) (CategoryTheory.End X) :=
  ⟨CategoryTheory.End.of⟩

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject BSD.SharedCat
open scoped ENNReal

universe v u

namespace BSD.P2.Grid
open Ops

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]

def subGauge (X : C) : Gauge (End X) (Subobject X) where
  fin S := esize S ≠ ∞
  size := rsize
  push f := push f.asHom
  fin_bot := roof_bot X
  fin_down := roof_down
  fin_sup := roof_sup
  size_bot := rsize_bot X
  size_lt := rsize_lt
  valuation := rsize_modular
  push_zero := push_zero
  push_one := push_id
  push_add f g := push_add_le f.asHom g.asHom
  push_neg f := push_neg f.asHom
  push_mul f g S := push_comp g.asHom f.asHom S
  push_sup f := push_sup f.asHom
  fin_push f := roof_push f.asHom
  size_push_le f := rsize_push_le f.asHom

variable {X Y Z : C}

@[simp] lemma subGauge_fin (S : Subobject X) :
    (subGauge X).fin S ↔ esize S ≠ ∞ := Iff.rfl

@[simp] lemma subGauge_size (S : Subobject X) :
    (subGauge X).size S = rsize S := rfl

@[simp] lemma subGauge_push (f : End X) (S : Subobject X) :
    (subGauge X).push f S = push f.asHom S := rfl

variable {d : Type}

/-- A (possibly local) grid realization. -/
structure Realization (P : Presentation d) (D : Finset d) (X : C) where
  density : ℝ
  W : Box d → Subobject X
  eval : P.Poly →+* End X
  density_nonneg : 0 ≤ density
  W_compare {B C} : (∀ i ∈ D, B i ≤ C i) → W B ≤ W C
  fin_W (B) : esize (W B) ≠ ∞
  size_W (B) : rsize (W B) = density * B.volOn D
  W_separate {B C : Box d} {i} : i ∈ D → (B i).snd ≤ (C i).fst → W B ⊓ W C = ⊥
  eval_rel {e} : P.EqLive D e → eval (P.rel e) = 0
  bounds_X {l} : P.Live D l → ∀ B,
    push (eval (MvPolynomial.X l)).asHom (W B) ≤ W (B + P.shift l)

variable {P : Presentation d} {D : Finset d}

namespace Realization
variable (M : Realization P D X)

def model : Model P D (End X) (Subobject X) where
  toGauge := subGauge X
  density := M.density
  density_nonneg := M.density_nonneg
  W := M.W
  W_compare := M.W_compare
  fin_W := M.fin_W
  size_W := M.size_W
  W_separate := M.W_separate
  eval := M.eval
  eval_rel := M.eval_rel
  bounds_X := M.bounds_X

@[simp] lemma model_gauge : M.model.toGauge = subGauge X := rfl
@[simp] lemma model_density : M.model.density = M.density := rfl
@[simp] lemma model_W : M.model.W = M.W := rfl
@[simp] lemma model_eval : M.model.eval = M.eval := rfl

def roof (B : Box d) : Roof X := ⟨M.W B, M.fin_W B⟩
@[simp] lemma roof_cut (B : Box d) : (M.roof B).cut = M.W B := rfl

lemma W_mono : Monotone M.W := M.model.W_mono

section
variable [DecidableEq d] {T : Finset d} (h : T ⊆ D) (F : Box d)

/-- Keep the ambient unchanged; freeze the inactive coordinates to `F`. -/
def freeze : Realization P T X :=
  let m := M.model.freeze h F
  { density := m.density
    W := m.W
    eval := m.eval
    density_nonneg := m.density_nonneg
    W_compare := m.W_compare
    fin_W := m.fin_W
    size_W := m.size_W
    W_separate := m.W_separate
    eval_rel := m.eval_rel
    bounds_X := m.bounds_X }

lemma freeze_model : (M.freeze h F).model = M.model.freeze h F := rfl

@[simp] lemma freeze_density :
    (M.freeze h F).density = M.density * F.volOn (D \ T) := rfl

@[simp] lemma freeze_W (B) : (M.freeze h F).W B = M.W (Box.mix T B F) := rfl

@[simp] lemma freeze_eval : (M.freeze h F).eval = M.eval := rfl
end

end Realization

/-- Global intertwiner. -/
structure Intertwines (M : Realization P D X) (N : Realization P D Y)
    (f : X ⟶ Y) : Prop where
  push_W (B : Box d) : push f (M.W B) ≤ N.W B
  comm_X {l} (h : P.Live D l) :
    (M.eval (MvPolynomial.X l)).asHom ≫ f = f ≫ (N.eval (MvPolynomial.X l)).asHom

namespace Intertwines

lemma refl (M : Realization P D X) : Intertwines M M (𝟙 X) where
  push_W B := (push_id _).le
  comm_X _ := by simp

variable {M : Realization P D X} {N : Realization P D Y} {f : X ⟶ Y}

lemma trans (hf : Intertwines M N f) {Q : Realization P D Z} {g : Y ⟶ Z}
    (hg : Intertwines N Q g) : Intertwines M Q (f ≫ g) where
  push_W B := by
    rw [push_comp]
    exact (push_mono _ (hf.push_W B)).trans (hg.push_W B)
  comm_X hl := by rw [← Category.assoc, hf.comm_X hl, Category.assoc, hg.comm_X hl,
    Category.assoc]

lemma freeze [DecidableEq d] {T : Finset d} (h : T ⊆ D) (F : Box d)
    (hf : Intertwines M N f) : Intertwines (M.freeze h F) (N.freeze h F) f where
  push_W _ := hf.push_W _
  comm_X hl := hf.comm_X (hl.mono h)

end Intertwines

end BSD.P2.Grid

end OAI.NumberTheory.BirchSwinnertonDyer
