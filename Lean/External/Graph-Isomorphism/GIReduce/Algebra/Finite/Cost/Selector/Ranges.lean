module

public import GIReduce.Algebra.Finite.Cost.Bounds.Accounting

@[expose] public section

/-!
# Materializing the rows of label ranges and cyclic submodules
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Ranges

open Module RowProgram

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    (N : Frame.{u,v} p P) {B : Subalgebra (ZMod p) (End (ZMod p) N.V)}

def rowPairs (xs : List (Label B)) :=
  xs.flatMap fun x => N.coords.gens.map fun v => (x.val.val,v)

def reduce (ps : List (End (ZMod p) N.V × N.V)) : Plan (ZMod p) N.V (List N.V) :=
  (images ps).bind fun l => extract l N.coords.tests

def reduceUnits (b k : ℕ) := k + (7*k+3)*b
def rangeLimit (b : ℕ) := reduceUnits b (b^2*b)
def cyclicLimit (b : ℕ) := reduceUnits b (b^2+1)

theorem reduce_run (ps : List (End (ZMod p) N.V × N.V)) :
    (reduce N ps).run service = echelon (ps.map fun z => z.1 z.2) N.coords.tests := by
  rw [reduce,Query.run_bind,images_run,extract_run]

theorem range_run (xs : List (Label B)) :
    (reduce N (rowPairs N xs)).run service = N.partSum xs := by
  rw [reduce_run]
  simp [rowPairs,Frame.partSum,List.map_flatMap,Function.comp_def]
  rfl

theorem part_run (x : Label B) :
    (images (rowPairs N [x])).run service = N.partRows x := by
  rw [images_run]
  simp [rowPairs,Frame.partRows,Function.comp_def]

def cyclicPairs (v : N.V) := (data N).gens.map fun z => (z.val,v)

theorem cyclic_run (v : N.V) :
    (reduce N (cyclicPairs N v)).run service = N.cyclicRows (data N) v := by
  rw [reduce_run,cyclicPairs,List.map_map]
  rfl

variable {N} {c : Capacity P} {h : ℕ} (e : Fits c N h)
include e

theorem reduce_bound (ps : List (End (ZMod p) N.V × N.V)) {k : ℕ} (hk : ps.length ≤ k) :
    units (reduce N ps) ≤ reduceUnits c.b k := by
  rw [reduce,units_bind,images_units,images_run]
  refine Nat.add_le_add hk ((extract_units _ _).trans ?_)
  rw [List.length_map]
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _)
    ((le_max_right _ _).trans e.width)

def rangeFee (xs : List (Label B)) (hx : xs.length ≤ c.b^2) : Fee (rangeLimit c.b) :=
  ⟨_,reduce_bound e (rowPairs N xs) (by
    simpa [rowPairs,List.length_flatMap] using
      Nat.mul_le_mul hx ((le_max_left N.coords.gens.length N.coords.tests.length).trans e.width))⟩

def cyclicFee (v : N.V) : Fee (cyclicLimit c.b) :=
  ⟨_,reduce_bound e (cyclicPairs N v) ((List.length_map ..).le.trans (data_bounds e).1)⟩

def partFee (x : Label B) : Fee c.b :=
  ⟨units (images (rowPairs N [x])), by
    rw [images_units]
    simpa [rowPairs] using (le_max_left N.coords.gens.length N.coords.tests.length).trans e.width⟩

end GI.FiniteAlgebra.Dispatch.Cost.Ranges
