module

public import GITheory.Auxiliary.Projection.Pair

@[expose] public section

/-!
# Each projected test is itself a two-correction vector problem

One side acts by its original permutation matrices and coefficients.
The other has trivial permutation group and the current algebra.
No vector space or faithful coefficient module has to grow.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace Side

def fixed (E : Subalgebra F (RowEnd F V)) : Side F Unit V where
  coeff := E
  action := 1
  commute _ _ _ := by simp

variable {E : Subalgebra F (RowEnd F V)}

theorem fixed_cross (h : Cross A.operators E) :
    Cross A.operators (fixed E).operators := by
  apply h.mono (Set.Subset.refl _)
  rintro a (ha | ⟨⟨g,u⟩,rfl⟩)
  · exact ha
  · have he : g = 1 := Subsingleton.elim _ _
    rw [he,(fixed E).correction]
    exact extend_mem u

def question (A : Side F G V) (E : Subalgebra F (RowEnd F V)) (x y : V) : Set G :=
  {g | ∃ (u : A.coeffˣ) (v : Eˣ), push (push x (A.matrix (g,u))) (extend v) = y}

theorem question_iff (g : G) : g ∈ A.question E x y ↔ (g,1) ∈ A.solutions (fixed E) x y := by
  simp only [solutions,question,Set.mem_ofPred_eq,correction]
  rfl

theorem closed (h : Cross A.operators E) (x y : V) : TernaryClosed (A.question E x y) := by
  intro a b c ha hb hc
  have he := ternary (fixed_cross h) x y ((question_iff a).mp ha)
    ((question_iff b).mp hb) ((question_iff c).mp hc)
  rw [question_iff]
  exact he

end Side

namespace Stage

variable (S : Stage A.operators B.operators x)

theorem independent : Cross A.operators (Side.fixed S.E).operators :=
  Side.fixed_cross (S.cross.right _)

theorem projected [Module.Finite F V] (g : G) :
    g ∈ A.question S.E x y ↔ ∃ u : A.coeffˣ, S.Pass y (A.matrix (g,u)) := by
  simp only [Side.question,Set.mem_ofPred_eq,Pass,unit_test]

variable {S} [Finite (RowEnd F V)] [Module.Finite F V]

theorem Live.necessary (e : S.Live y) {g : G} {l : H} (h : (g,l) ∈ A.solutions B x y) :
    g ∈ A.question S.E x y ∧ l ∈ B.question S.D x y := by
  obtain ⟨u,v,he⟩ := h
  obtain ⟨hp,hq⟩ := e.both (A.mat_mem (g,u)) (B.mat_mem (l,v)) he
  exact ⟨(S.projected _).mpr ⟨u,hp⟩,(S.flip.projected _).mpr ⟨v,hq⟩⟩

omit [Module.Finite F V] in
theorem Live.advance (e : S.Live y) (a : A.coeffˣ) (b : B.coeffˣ)
    (ha : S.Pass y (A.matrix (1,a))) (hb : S.flip.Pass y (B.matrix (1,b))) :
    let z := Projection.shift y (extend a) (extend b)
    S.next.Live z ∧ A.solutions B x z = A.solutions B x y := by
  rw [A.correction] at ha
  rw [B.correction] at hb
  exact ⟨e.shift (A.ext_mem a) (B.ext_mem b) (A.compatible a) (B.compatible b) ha hb,
    Side.shift_exact S.cross a b⟩

end Stage

end GI.Auxiliary.Projection
