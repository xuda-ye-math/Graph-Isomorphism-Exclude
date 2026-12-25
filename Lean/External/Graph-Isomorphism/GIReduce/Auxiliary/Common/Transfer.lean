module

public import GIReduce.Auxiliary.Common.Coordinates
public import GITheory.Auxiliary.Common.Equation

@[expose] public section

/-!
# Passing from the final projection record to the common algebra

All coordinates come from the saved lifts and the explicit bases
on the original vector space. The output equation has the same
label set as the initial two-correction problem.
-/

noncomputable section

namespace GI.Auxiliary.Projection.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Common

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V} {x y : V}
  [Finite (RowEnd F V)] {n : ℕ} {l : List G} {r : List H}
  (T : Projection.Common A B x y l r n)

def data : Data F V :=
  ⟨x,T.stage.D,T.stage.E,T.spaces.2.1.symm.trans T.spaces.2.2,T.stage.comm⟩

variable [DecidableEq F] {m : ℕ} (b : Basis (Fin n) F V) (a : Basis (Fin m) F A.coeff)

def sectionOf : T.data.Section :=
  T.data.sectionOf (T.records.left.algebra b a).2 b

def model := T.data.model (T.sectionOf b a)

def basis : IndexedBasis F T.data.M :=
  T.data.basis (T.records.left.algebra b a).2 b

theorem dimension : (T.basis b a).1 ≤ n :=
  T.data.dimension _ b

def targetUnit := Units.map T.data.right.toMonoidHom T.value

theorem range_left : (T.model b a).read.range = T.stage.U :=
  T.data.read_range.trans T.spaces.2.1.symm

theorem range_right : (T.model b a).read.range = T.stage.W :=
  (T.range_left b a).trans T.spaces.1

theorem first : (T.model b a).Supports A := by
  refine ⟨T.stage.cross.right _,?_⟩
  rw [T.range_left]
  rfl

theorem second : (T.model b a).flip.Supports B := by
  refine ⟨T.stage.flip.cross.right _,?_⟩
  rw [Regular.flip_range,T.range_right]
  rfl

theorem transport :
    A.solutions B x y = (T.model b a).equation A B T.targetUnit := by
  rw [← Regular.restricted_eq (T.first b a) (T.second b a)]
  ext ⟨g,h⟩
  rw [T.exact,Regular.restricted,Set.mem_ofPred_eq,T.range_left,T.spaces.1]
  rfl

end GI.Auxiliary.Projection.Common
