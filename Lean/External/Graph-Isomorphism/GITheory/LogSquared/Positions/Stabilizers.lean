module

public import GITheory.LogSquared.Positions.Reciprocal
public import GITheory.LogSquared.Positions.Repeat

@[expose] public section

/-!
# Computing the two subgroups attached to a frame
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

open GI.Service
namespace Named
variable {G X I : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (A : Named G I) [∀ i, Fintype (A.V i)] [∀ i, DecidableEq (A.V i)]
    [∀ i, Fintype (A.covectors i)] [∀ i, DecidableEq (A.covectors i)]
    (D : Domain G X)

def vectorStep (v : A.Vectors) := Sift.stabilizerList (A.action v.1).vectors v.2

def formStep (f : A.Forms) := Sift.stabilizerList (Movement.dual (A.action f.1)).vectors f.2

def rowList (x : A.Frame) (s : List G) :=
  Tests.loop D A.formStep x.2 (Tests.loop D A.vectorStep x.1 s)

theorem rowList_eq (x : A.Frame) (s : List G) :
    listGroup (A.rowList D x s) = listGroup s ⊓ A.row x := by
  rw [rowList,Tests.loop_eq D A.atForm A.formStep
      (fun _ _ => Sift.stabilizerList_correct _ _ _),
    Tests.loop_eq D A.atVector A.vectorStep (fun _ _ => Sift.stabilizerList_correct _ _ _),
    A.row_eq,inf_assoc]

theorem rowList_bound (x : A.Frame) (s : List G) :
    (A.rowList D x s).length ≤ Fintype.card X ^ 2 :=
  Tests.loop_bound _ _ _ _

variable [Fintype I] {s : List G} (hs : listGroup s = ⊤)

def testList (x : A.Frame) (s : List G) := A.rowList D (A.reciprocal x) s

include hs in
theorem testList_eq (x : A.Frame) : listGroup (A.testList D x s) = A.test x := by
  rw [testList,rowList_eq,hs,top_inf_eq,A.reciprocal_row]

end Named

end GI.LogSquared.Positions
end

