module

public import GIReduce.Auxiliary.Common.Transfer
public import GIReduce.Auxiliary.Common.Lift

@[expose] public section

/-!
# Initial balanced record from a projection exit

The matrix basis, the two kernel bases and the original generator
lists determine the record. The reversed side uses the opposite
basis in the common algebra.
-/

noncomputable section

namespace GI.Auxiliary.Projection.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Common

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V} {x y : V}
  [Finite (RowEnd F V)] {n : ℕ} {l : List G} {r : List H}
  (T : Projection.Common A B x y l r n)

variable [DecidableEq F] {m j : ℕ} (b : Basis (Fin n) F V) (a : Basis (Fin m) F A.coeff)
    (c : Basis (Fin j) F B.coeff)

def leftEnd : (T.model b a).Endpoint A n (T.basis b a).1 where
  support := T.first b a
  vector := b
  common := (T.basis b a).2
  coeff := ⟨m,a⟩
  source := T.records.left.algebra b a
  cross := T.records.right.algebra b c
  gens := l
  full := by
    have h := congrArg listGroup T.records.left.labels
    exact h.symm.trans T.records.left.lifts.full

def rightEnd : (T.model b a).flip.Endpoint B n (T.basis b a).1 where
  support := T.second b a
  vector := b
  common := (T.basis b a).2.map (opLinearEquiv F)
  coeff := ⟨j,c⟩
  source := T.records.right.algebra b c
  cross := T.records.left.algebra b a
  gens := r
  full := by
    have h := congrArg listGroup T.records.right.labels
    exact h.symm.trans T.records.right.lifts.full

omit [DecidableEq F] in
theorem finite : Finite T.data.M := Finite.of_surjective _ T.data.onto

attribute [local instance] finite

open GI.Auxiliary.Common.Regular

def record : Record (T.leftEnd b a c) (T.rightEnd b a c) (A.solutions B x y) ⊤ := by
  let f := T.leftEnd b a c
  let g := T.rightEnd b a c
  have hR := (T.model b a).flip_range.trans (T.range_right b a)
  exact ⟨Rows.top f.common,T.targetUnit,Algebra.mem_top,
    (T.transport b a).trans ((T.model b a).beginAt A B _).symm,
    f.support.start (T.range_left b a) T.records.left.lifts,
    g.support.start hR T.records.right.lifts,
    (f.support.imagePairs_order _ _).trans T.records.left.labels,
    (g.support.imagePairs_order _ _).trans T.records.right.labels⟩

def ready : Record.Ready (T.leftEnd b a c) (T.rightEnd b a c) (A.solutions B x y) :=
  ⟨⊤,T.record b a c,(T.first b a).initial,(T.second b a).initial⟩

end GI.Auxiliary.Projection.Common
