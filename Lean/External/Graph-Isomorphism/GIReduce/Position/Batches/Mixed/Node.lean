module

public import GIReduce.Position.Batches.Mixed.Certified

@[expose] public section

/-!
# One node of the mixed recursion

A node records one presentation, its full projective action, its two
vectors and bases of the vector space and coefficient algebra. The field,
permutation point type, layout labels and test parameter stay fixed.
-/

namespace GI.Position.Batches.Mixed

open Tables GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module BudgetTest

universe u v w

structure Node (G : Type) (ι : Type v) (P : Type) (F : Type w) (t : ℕ)
    [Group G] [DecidableEq ι] [Field F] where
  X : Type
  [finiteX : Fintype X]
  [decX : DecidableEq X]
  A : Layout G X ι
  L : Type
  [groupL : Group L]
  [finiteL : Finite L]
  η : L →* A.ambient
  R : Presentation A η P t
  V : Type u
  [addV : AddCommGroup V]
  [moduleV : Module F V]
  C : Type u
  [ringC : Ring C]
  [algebraC : Algebra F C]
  [moduleC : Module Cᵐᵒᵖ V]
  [tower : IsScalarTower F Cᵐᵒᵖ V]
  D : Context F A.ambient V C
  hc : A.LocalCommutes D
  x : V
  y : V
  n : ℕ
  m : ℕ
  b : Basis (Fin n) F V
  a : Basis (Fin m) F C

namespace Node

attribute [instance] finiteX decX groupL finiteL addV moduleV ringC algebraC moduleC tower

variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F] (N : Node.{u} G ι P F t)

abbrev degree := Fintype.card N.X

abbrev solutions := mixedSet (N.D.action.comap N.η) N.C N.x N.y

structure Result where
  answer : Option (GeneratorCoset N.L)
  sound : answers answer = N.solutions
  short : Short answer

abbrev Rows := Roster ((subsets N.A.action).comap N.η)

structure Cover where
  p : N.Rows
  covers : ∀ I : Finset N.X, I.Nonempty → I.card ≤ t → ∃ B ∈ p.points, I ⊆ B
  active : ∀ B ∈ p.points, B.Nonempty

variable (p : N.Rows) (i : p.Index)

abbrev Vector := VectorQuestion p N.D N.x i

abbrev Valid (q : N.Vector p i) :=
  (N.A.shrink (p.atRow i)).LocalCommutes (smaller p N.D N.x i q)

theorem decreases (C : N.Cover) (i : C.p.Index) :
    Fintype.card (N.A.kept (C.p.atRow i)) < N.degree :=
  N.A.decreases _ (C.active _ (C.p.atRow_mem i))

theorem section_of_parent :
    IsSection (N.A.outer N.η).range
      ((N.A.shrink (p.atRow i)).outer (N.A.childMap N.η p i)).range :=
  child_section p i

end Node
end GI.Position.Batches.Mixed
