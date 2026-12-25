module

public import GIMachine.Quartic.Solvable.Inspect.Operators
public import GIMachine.Quartic.Affine.Operators.Flat

@[expose] public section

/-!
# The common kernel cut for a nonreduced operator algebra

Each nilpotent row is applied to every spanning vector. The equations
are indexed first by the nilpotent row and then by the separating probe.
Eliminating this rectangular system returns the exact common-kernel
rows chosen in the solvable dispatcher.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable

open GI.RAM.Quartic Formula GI.FiniteAlgebra
open scoped IsMulCommutative

namespace Frame

variable (F : Frame)

def constraints (xs : List F.N.action.operators) :=
  (xs ×ˢ F.N.coords.tests).map fun t => t.2.comp t.1.val

theorem constraints_length (xs : List F.N.action.operators) :
    (F.constraints xs).length = xs.length * F.N.coords.tests.length := by
  rw [constraints,List.length_map,List.length_product]

theorem constraints_exact [IsMulCommutative F.N.action.operators] :
    Elimination.tests (F.constraints (GI.FiniteAlgebra.Solvable.nilRows F.opData)) =
      GI.FiniteAlgebra.Solvable.commonTests F.N.coords F.opData := by
  rw [Elimination.tests,constraints,List.map_map]
  rfl

theorem flatten (xs : List F.N.action.operators) (v : F.N.V) :
    Coeff.vector (xs ×ˢ F.N.coords.tests) (fun t => t.2 (t.1.val v)) =
      Elimination.row (F.constraints xs) v := by
  rw [Elimination.row,Elimination.values,constraints,List.map_map]
  rfl

theorem layout (xs : List F.N.action.operators) (v : F.N.V) :
    F.rows (xs.map (F.N.action.evaluate v)) =
      Coeff.matrix xs F.N.coords.tests (fun T c => c (T.val v)) := by
  rw [rows,Elimination.rows,List.map_map]
  rfl

end Frame

namespace Data

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)

include h

theorem constraint_row (ts : ∀ i, List (F i).N.action.operators) (v : ∀ i, (F i).N.V)
    (ht : Word Γ (fun i => Elimination.rows (F i).opData.tests (ts i)))
    (hv : Word Γ (fun i => (F i).row (v i))) :
    Word Γ (fun i => Elimination.row ((F i).constraints (ts i)) (v i)) := by
  have entries := (h.opColumn ts v ht hv).congr (fun i => (F i).layout _ _)
  exact (Operators.flatten ts (fun i => (F i).N.coords.tests)
    (fun i T c => c (T.val (v i))) h.width entries).congr (fun i => (F i).flatten _ _)

theorem constraints (ts : ∀ i, List (F i).N.action.operators)
    (ht : Word Γ (fun i => Elimination.rows (F i).opData.tests (ts i))) :
    Word Γ (fun i => Elimination.rows ((F i).constraints (ts i)) (F i).N.coords.gens) := by
  let n := fun i => (F i).N.coords.gens.length
  have basis := Elimination.all_rows (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (cs := fun i => (F i).N.coords.tests) (xs := fun i => (F i).N.coords.gens) h.width h.basis
  have each := (h.liftFin n).constraint_row (fun z => ts z.1)
    (fun z => (F z.1).N.coords.gens.get z.2) (ht.liftFin n) basis
  apply (Elimination.map_rows (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (cs := fun i => (F i).constraints (ts i)) (l := fun i => (F i).N.coords.gens)
    (fun _ => id) h.span each).congr
  intro i
  rw [List.map_id]

theorem common [∀ i, IsMulCommutative (F i).N.action.operators] :
    Word Γ (fun i => (F i).rows
      (GI.FiniteAlgebra.Solvable.commonRows (F i).N.coords (F i).opData)) := by
  let ts := fun i => GI.FiniteAlgebra.Solvable.nilRows (F i).opData
  have ht := h.orderedOperators.nilRows
  have len := Elimination.count (p := fun i => (F i).p) (V := fun i => (F i).N.action.operators)
    (cs := fun i => (F i).opData.tests) (xs := ts) ht
  have cnt := (len.mul h.width).congr (fun i => ((F i).constraints_length (ts i)).symm)
  apply (Elimination.kernel_with (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (fun i => (F i).constraints (ts i)) (fun i => (F i).N.coords.tests)
    (fun i => (F i).N.coords.gens) h.prime cnt h.width (h.constraints ts ht) h.basis).congr
  intro i
  unfold ts
  rw [Frame.constraints_exact]
  rfl

end Data
end GI.RAM.First.Quartic.Inflation.Solvable
