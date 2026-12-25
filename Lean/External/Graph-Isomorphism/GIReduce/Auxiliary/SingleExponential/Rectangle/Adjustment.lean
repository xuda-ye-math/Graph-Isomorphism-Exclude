module

public import GIReduce.Auxiliary.SingleExponential.Rectangle.Solve
public import GITheory.Auxiliary.SingleExponential.Rectangle.Action

@[expose] public section

/-!
# One centralizing section with prescribed identity

Only the identity is handled separately. At all other labels
the ordered kernel calculation chooses the adjusted matrix.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [DecidableEq G] [DecidableEq F] [Finite (RowEnd F V)] [Group.IsPerfect G]
    (E : Family F G (RowEnd F V)) [IsSimpleRing E.coeff] {m n : ℕ}
    (a : Basis (Fin m) F E.coeff) (b : Basis (Fin n) F V)

def sectionLift (g : G) : Adjusted E g :=
  if h : g = 1 then h.symm ▸ Adjusted.one E else solve E a (rowEndBasis b) g

def sectionOf : Adjustment E where
  lift := sectionLift E a b
  one := by simp [sectionLift,Adjusted.one]

theorem nonidentity {g : G} (h : g ≠ 1) :
    ((sectionOf E a b).lift g).matrix = (solve E a (rowEndBasis b) g).matrix := by
  simp [sectionOf,sectionLift,h]

end GI.Auxiliary.SingleExponential.Rectangle
