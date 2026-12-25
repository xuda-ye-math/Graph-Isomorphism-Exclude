module

public import GIMachine.Auxiliary.SingleExponential.Components.Lift.Family
public import Isomorphism.SingleExponential.Auxiliary.Components.Size

@[expose] public section

/-!
# The normalized entry on a moving stabilizer

Sift each new generator and the tail through the two original ordered
matrix lists. Apply the tail to the target using these actual lifts,
then keep the same ambient data over the new subgroup.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

namespace Entry

variable (e : Entry)

abbrev evaluated (P : Family e.F e.G e.W) :=
  Lift.value e.u e.faithful e.ambient.2 P e.listed

theorem evaluated_ok (P : Family e.F e.G e.W) (g : e.G) : P.allows g (e.evaluated P g) :=
  Lift.allowed e.u e.faithful e.ambient.2 P e.listed e.listed_top g

def calibrated : Entry where
  p := e.p
  G := e.G
  X := e.X
  D := e.D
  π := e.π
  inj := e.inj
  gens := e.gens
  top := e.top
  W := e.W
  P := e.P.refresh _ (e.evaluated_ok e.P)
  R := e.R.refresh _ (e.evaluated_ok e.R)
  V := e.V
  U := e.U
  L := e.L
  fixed := e.fixed.refresh _ _ (e.evaluated_ok e.P) (e.evaluated_ok e.R)
  simpleRight := e.simpleRight
  simpleLeft := e.simpleLeft
  x := e.x
  y := e.y
  ambient := e.ambient
  vBasis := e.vBasis
  uBasis := e.uBasis
  lBasis := e.lBasis
  aBasis := e.aBasis
  bBasis := e.bBasis
  positive := e.positive

theorem calibrated_goal : e.calibrated.goal = e.goal :=
  refreshed _ _ (e.evaluated_ok e.P) (e.evaluated_ok e.R) _ _

end Entry

namespace Pending

variable (p : Pending) (f : p.Frame)

def next : Entry :=
  p.e.calibrated.restrict f.K f.localList f.local_top f.z _ _
    (p.e.calibrated.P.base f.z) (p.e.calibrated.R.base f.z)

theorem next_goal : (p.next f).goal = {g : f.K | g.val * f.z ∈ p.e.goal} :=
  (p.e.calibrated.restricted f.K f.localList f.local_top f.z _ _
    (p.e.calibrated.P.base f.z) (p.e.calibrated.R.base f.z)).trans
      (congrArg (fun S : Set p.e.G => {g : f.K | g.val * f.z ∈ S}) p.e.calibrated_goal)

theorem next_iff (g : f.K) : g ∈ (p.next f).goal ↔ g.val * f.z ∈ p.e.goal :=
  Set.ext_iff.mp (p.next_goal f) g

theorem next_dimension : (p.next f).dimension = p.e.dimension := rfl
theorem next_degree : (p.next f).degree = p.e.degree := rfl
theorem next_drop : 8 * (p.next f).dimension < p.delayed.M := entries.fits p

end Pending
end GI.RAM.Auxiliary.SingleExponential.Components
