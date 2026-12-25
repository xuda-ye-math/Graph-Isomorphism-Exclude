module

public import Isomorphism.LogSquared.InductionRAM.Cell
public import Isomorphism.LogSquared.InductionRAM.Witness
public import GIReduce.Bound.LogSquared.Central.Scalar
public import Isomorphism.LogSquared.AffineRAM.Grid

@[expose] public section

/-! # Keep the full local action until all rows are synchronized -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 800000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Survey
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.Vector.Affine.Frame.Chief (search Settled)
open scoped IsMulCommutative
variable (main : GI.CFSG) (r : ℕ) (u : Leaf j)

open GI.LogSquared.Models GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Source GI.Position.Batches GI.Tables
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.LogSquared.DigitRAM GI.LogSquared.DigitRAM.Fiber
open GI.FiniteAlgebra.Transport
open GI.Quartic.OrdinaryRAM.Regular.Layers

def induce [DecidableEq P] (C : N.Restriction) : N.G →* Wreath C.child.G C.Row where
  toFun g := ⟨fun i => C.route i g,C.outer.toPerm g⟩
  map_one' := Wreath.ext (funext C.route_one) (map_one _)
  map_mul' g h := by
    refine Wreath.ext (funext fun i => ?_) (map_mul _ _ _)
    change C.route i (g*h) = C.route i g * C.route ((C.outer.toPerm g)⁻¹ i) h
    rw [C.outer.inv_toPerm_apply,C.route_mul]

def original : Numbered u.m u.m u.M.G where
  action := u.u
  injective := u.view.faithful
  gens := u.M.gens
  generated := u.M.generated
  classBound := GammaHat.of_injective _ u.view.faithful (GammaHat.perm (by simp))

theorem rows_bound : (last main r u).reps.length ≤ (base main r u).k := by
  have e := (last main r u).bound.trans ((u.M.dimension_le u.h.card).trans
    (Nat.pow_le_pow_left (Chief.log_domain _ _) j))
  apply e.trans
  have h := LogSquaredBudget.domain_two u.d u.N
  change _ ≤ LogSquaredBudget.domain u.d u.N ^ (index j+1)
  apply Nat.pow_le_pow_right (by omega)
  unfold index ScalarTable.cap
  omega

variable (K : Cyclic.Block) (cv : CoverFacts) (pol : PolarFacts) (o : Origin u)
    (v w : u.M.V)

abbrev atRow (i l : (last main r u).Row) :=
  cell main r u K cv pol o ((last main r u).row v i) ((last main r u).row w l)

def grid : Tables.Grid (last main r u).child.G :=
  ⟨(last main r u).reps.length,fun i l => (atRow main r u K cv pol o v w i l).2.data⟩

def outerJob : MatrixJob j r where
  s := base main r u
  G := u.M.G
  m := u.m
  R := original u
  t := grid main r u K cv pol o v w
  small := rows_bound main r u
  f := induce (last main r u)

theorem entries (i l : (last main r u).Row) :
    Tables.entries (grid main r u K cv pol o v w).cell i l =
      {g | (last main r u).child.action.act g ((last main r u).row v i) =
        (last main r u).row w l} :=
  cell_exact main r u K cv pol o _ _

end Survey
end GI.LogSquared.CentralRAM
end
