module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Dispatch
public import Isomorphism.SingleExponential.Auxiliary.Components.Subfields.Linear

@[expose] public section

/-!
# Synchronization from the two failed-level procedures

Linearization either restricts the original goal or gives at most a
square of the original number of rows. The charge at the beginning of
the scan retains the original number, even when the ordering of the
new rows has changed.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Double.Site Double.Site.Prepared
open GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

variable {c : ℕ} (k : SmallFailed c largeLevelC) (m : ThinFailed c)

section

variable {w : Site} (d : Displayed w.x) (a : Part w) (h : a.Bounds) {r : Hand}

def linearScan (A : a.q.DemandAt r) (lin : A.Linear)
    (b : Tree.SquarePaid A (Fintype.card w.j.X) (allowance w)) (hs : 1 ≤ Fintype.card w.j.X) :
    Reduction.Result a c :=
  let z := Cursor.start a.q hs lin
  a.atExit k m d h A lin b hs z.final z.stopped

def afterLinear (A : a.q.DemandAt r) (b : A.Paid w.j.degree (allowance w))
    (hs : 1 ≤ Fintype.card w.j.X) : a.q.LinearStep r A → Reduction.Result a c
  | .cut x => a.stop x
  | .selected B lin count size =>
    a.linearScan k m d h B lin (Tree.SquarePaid.of_paid b count size) hs

end

def synchronize : Synchronize c :=
  fun d a h r A b fail =>
    a.afterLinear k m d h A b (one_le_degree_of_not_successful a.q A fail)
      (a.q.linearSolved r A fail)

end GI.RAM.Auxiliary.SingleExponential.Components.Part
