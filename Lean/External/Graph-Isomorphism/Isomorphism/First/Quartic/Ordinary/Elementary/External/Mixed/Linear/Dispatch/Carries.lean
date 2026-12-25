module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Power
public import GIMachine.Quartic.Affine.Operators.Solvable
public import GIMachine.Quartic.Elimination.Intersect

@[expose] public section

/-!
# Computing the scalar carrying operators

The probes run first over the source rows, then over the coordinate
tests. The carried vector is first reduced modulo the target, in the
same order as in the semantic list of homogeneous equations.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra
open Solvable.Scalar (chart encode)
open scoped IsMulCommutative

namespace Powers

variable {α : Type} {Γ : Formula.Context α}

section Layout

variable (B : Solvable.Frame) (r s : List B.N.V)

def tests := (r ×ˢ B.N.coords.tests).map fun t =>
  t.2.comp ((reduceRows s B.N.coords.tests).comp (B.N.action.evaluate t.1))

theorem size : (tests B r s).length = r.length * B.N.coords.tests.length := by
  rw [tests,List.length_map,List.length_product]

theorem exact_tests : Elimination.tests (tests B r s) = B.N.action.carryTests B.N.coords r s := by
  rw [Elimination.tests,tests,List.map_map]
  rfl

def value (T : B.N.action.operators) (v : B.N.V) :=
  reduceRows s B.N.coords.tests (T.val v)

theorem packed (T : B.N.action.operators) :
    Coeff.vector (r ×ˢ B.N.coords.tests) (fun t => t.2 (value B s T t.1)) =
      Elimination.row (tests B r s) T := by
  rw [Elimination.row,Elimination.values,tests,List.map_map]
  rfl

theorem matrix (T : B.N.action.operators) :
    B.rows (r.map (value B s T)) =
      Coeff.matrix r B.N.coords.tests (fun v c => c (value B s T v)) := by
  rw [Solvable.Frame.rows,Elimination.rows,List.map_map]
  rfl

end Layout

variable {F : α → Solvable.Frame} (h : Solvable.Data Γ F)
    (r s : ∀ i, List (F i).N.V)
    (hr : Word Γ (fun i => (F i).rows (r i)))
    (hs : Word Γ (fun i => (F i).rows (s i)))

include h hr hs

theorem test_row (T : ∀ i, (F i).N.action.operators)
    (ht : Word Γ (fun i => Elimination.row (chart (F i)).tests (T i))) :
    Word Γ (fun i => Elimination.row (tests (F i) (r i) (s i)) (T i)) := by
  let n := fun i => (r i).length
  let v := fun z : Σ i, Fin (n i) => (r z.1).get z.2
  have images := (h.liftFin n).opEval (fun z => T z.1) v (ht.liftFin n)
    (Elimination.all_rows h.width hr)
  have values := Elimination.reduceRows (Γ := Γ.bindFin n)
    (p := fun z => (F z.1).p) (V := fun z => (F z.1).N.V)
    (fun z => (F z.1).N.coords.tests) (fun z => s z.1)
    (fun z => (T z.1).val (v z)) (h.prime.liftFin n) (h.width.liftFin n)
    (hs.liftFin n) images
  have table := Elimination.map_rows (l := r) (cs := fun i => (F i).N.coords.tests)
    (fun i => value (F i) (s i) (T i)) (Elimination.count hr) values
  exact (Operators.flatten r (fun i => (F i).N.coords.tests)
    (fun i v c => c (value (F i) (s i) (T i) v)) h.width
    (table.congr (fun i => matrix (F i) (r i) (s i) (T i)))).congr
    (fun i => packed (F i) (r i) (s i) (T i))

theorem test_table :
    Word Γ (fun i => Elimination.rows (tests (F i) (r i) (s i)) (chart (F i)).gens) := by
  let l := fun i => (chart (F i)).gens
  let n := fun i => (l i).length
  have each := test_row (h.liftFin n) (fun z => r z.1) (fun z => s z.1)
    (hr.liftFin n) (hs.liftFin n) (fun z => (l z.1).get z.2)
    (Elimination.all_rows (p := fun i => (F i).p) (V := fun i => (F i).N.action.operators)
      (cs := fun i => (chart (F i)).tests) (xs := l) h.opWidth h.opRows)
  apply (Elimination.map_rows (l := l) (cs := fun i => tests (F i) (r i) (s i))
    (fun _ => id) (Elimination.count h.opRows) each).congr
  intro i
  rw [List.map_id]

abbrev carrying (B : Solvable.Frame) (r s : List B.N.V) :=
  B.N.action.carryRows B.N.coords (chart B) r s

theorem carry :
    Word Γ (fun i => Elimination.rows (chart (F i)).tests (carrying (F i) (r i) (s i))) := by
  have dim := ((Elimination.count hr).mul h.width).congr
    (fun i => (size (F i) (r i) (s i)).symm)
  apply (Elimination.kernel_with (fun i => tests (F i) (r i) (s i))
    (fun i => (chart (F i)).tests) (fun i => (chart (F i)).gens)
    h.prime dim h.opWidth (test_table h r s hr hs) h.opRows).congr
  intro i
  rw [exact_tests]
  rfl

end Powers

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
