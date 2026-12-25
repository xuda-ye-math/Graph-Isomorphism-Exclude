module

public import GIMachine.Quartic.Solvable.Inspect.Frobenius
public import GIMachine.Quartic.Affine.Operators.Solvable

@[expose] public section

/-!
# Inspecting the ordered operator algebra of a solvable frame

The spanning operators are the ones computed from the presented
group generators. Evaluating the list at a vector gives a column
of applications in precisely the same order.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable

open GI.RAM.Quartic Formula GI.FiniteAlgebra
open scoped IsMulCommutative

namespace Data

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)

include h

theorem orderedOperators [∀ i, IsMulCommutative (F i).N.action.operators] :
    GI.RAM.Quartic.Inspect.Visible (p := fun i => (F i).p)
      (A := fun i => (F i).N.action.operators) Γ (fun i => (F i).opData) := by
  refine ⟨h.prime,h.opOne,h.opRows,?_⟩
  intro β Δ e inc x y hx hy
  exact (h.pull e inc.port inc.value).opMul x y hx hy

theorem opColumn (ts : ∀ i, List (F i).N.action.operators) (v : ∀ i, (F i).N.V)
    (ht : Word Γ (fun i => Elimination.rows (F i).opData.tests (ts i)))
    (hv : Word Γ (fun i => (F i).row (v i))) :
    Word Γ (fun i => (F i).rows ((ts i).map ((F i).N.action.evaluate (v i)))) := by
  let n := fun i => (ts i).length
  have k := Elimination.count (p := fun i => (F i).p)
    (V := fun i => (F i).N.action.operators) (cs := fun i => (F i).opData.tests) (xs := ts) ht
  have t := Elimination.all_rows (p := fun i => (F i).p)
    (V := fun i => (F i).N.action.operators) (cs := fun i => (F i).opData.tests) (xs := ts)
    h.opWidth ht
  exact Elimination.map_rows (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (cs := fun i => (F i).N.coords.tests) (l := ts)
    (fun i => (F i).N.action.evaluate (v i)) k
    ((h.liftFin n).opEval (fun z => (ts z.1).get z.2) (fun z => v z.1) t (hv.liftFin n))

theorem first (hn : ∀ i, 0 < (F i).N.dimension) :
    Word Γ (fun i => (F i).row ((F i).N.nonzero (hn i)).val) := by
  let C := fun i => (F i).N.coords
  have pivots := Elimination.echelon (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (fun i => (C i).tests) (fun i => (C i).gens) h.prime h.width h.basis
  exact Elimination.row_at (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (cs := fun i => (C i).tests) (xs := fun i => echelon (C i).gens (C i).tests)
    (i := fun i => ⟨0,hn i⟩) h.width pivots (Num.const Γ 0)

theorem cyclic (v : ∀ i, (F i).N.V) (hv : Word Γ (fun i => (F i).row (v i))) :
    Word Γ (fun i => (F i).rows ((F i).N.cyclicRows (F i).opData (v i))) :=
  Elimination.echelon (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (fun i => (F i).N.coords.tests)
    (fun i => (F i).opData.gens.map ((F i).N.action.evaluate (v i)))
    h.prime h.width (h.opColumn (fun i => (F i).opData.gens) v h.opRows hv)

end Data

end GI.RAM.First.Quartic.Inflation.Solvable
