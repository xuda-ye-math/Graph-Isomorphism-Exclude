module

public import GITheory.Bound.Linked.Linkage
public import GITheory.Bound.Linked.Support
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Action on numbered connected components

Keep the original row domain. The least index of each component
is active, with the entire component as fiber. All other indices
are fixed with empty fibers. This avoids computing a quotient type.
-/

namespace GI.Faithful.Linked.Parts

variable {Q I P : Type*} [Group Q] [DecidableEq P] [Fintype I] [LinearOrder I]
    {ρ : RightAction Q I} (A : Parts ρ P)

def head (i : I) := (A.component i).min' ⟨i,A.root _ _⟩

theorem head_mem (i : I) : A.head i ∈ A.component i := Finset.min'_mem _ _

theorem head_eq (i j : I) : A.head i = A.head j ↔ A.component i = A.component j := by
  constructor
  · intro h
    have hi := (A.connected i _).mpr (A.head_mem i)
    rw [h] at hi
    exact hi.trans ((A.connected j _).mpr (A.head_mem j)).symm
  intro he
  unfold head
  congr 1

theorem head_head (i : I) : A.head (A.head i) = A.head i :=
  (A.head_eq _ _).mpr ((A.connected i _).mpr (A.head_mem i)).symm

theorem head_move (i : I) (q : Q) :
    A.head (ρ.act (A.head i) q) = A.head (ρ.act i q) :=
  (A.head_eq _ _).mpr ((A.connected_move _ _ q).mpr ((A.head_eq _ _).mp (A.head_head i)))

def pushed : RightAction Q I where
  act i q := if A.head i = i then A.head (ρ.act i q) else i
  act_one i := by rw [ρ.act_one]; split <;> first | assumption | rfl
  act_mul i q h := by
    by_cases hi : A.head i = i
    · simp only [ite_eq_left hi,ite_eq_left (A.head_head _),A.head_move,ρ.act_mul]
    simp only [ite_eq_right hi]

theorem pushed_head (i : I) (q : Q) :
    A.pushed.act (A.head i) q = A.head (ρ.act i q) := by
  simp only [pushed,ite_eq_left (A.head_head i),A.head_move]

theorem pushed_dummy {i : I} (hi : A.head i ≠ i) (q : Q) : A.pushed.act i q = i :=
  ite_eq_right hi

variable {G X C : Type*} [Group G] (S : System G Q I X) (A : Parts S.rows P)

def grouped : System G Q I X where
  top := S.top
  rows := A.pushed
  points := S.points
  fiber i := {x | ∃ j, A.head j = i ∧ x ∈ S.fiber j}
  moves := by
    rintro g _ x ⟨j,rfl,hx⟩
    exact ⟨_,(A.pushed_head _ _).symm,S.moves g j x hx⟩

theorem grouped_solutions (a b : X → C) :
    (A.grouped S).solutions a b = S.solutions a b := by
  ext g
  constructor
  · exact fun h i x hx => h (A.head i) x ⟨i,rfl,hx⟩
  rintro h _ x ⟨i,_,hx⟩
  exact h i x hx

end GI.Faithful.Linked.Parts
