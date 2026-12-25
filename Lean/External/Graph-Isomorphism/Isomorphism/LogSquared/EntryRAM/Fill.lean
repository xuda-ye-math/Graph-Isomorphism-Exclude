module

public import Isomorphism.LogSquared.EntryRAM.Correction
public import Isomorphism.LogSquared.RecoveryRAM.Grid

@[expose] public section

/-! # The grid of a principal comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.RelativeEntry

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.RAM.First.Quartic.Inflation GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs.VectorRAM
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Vector.Homogeneous.Relative
open GI.LogSquared.Feedback GI.Tables GI.Tables.Fixed
open GI.LogSquared.Wide.Wire.Payload GI.LogSquared.Wide.Wire.RelativeRun
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : ℕ}
variable {main : GI.CFSG} {r : Rates}

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.Bound GI.Faithful.Ordinary.Frame.Mixed GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.ProjectedPlay (PairStage PairData Runs)

open GI.LogSquared.Models GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.FiniteAlgebra.Transport
open GI.LogSquared.CentralRAM
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Quartic.Inflation.Affine.Principal (Recorded)

namespace SurveyJob
variable (b : SurveyJob e r) (main : GI.CFSG) (q : b.M.VectorPair)

abbrev fill := VectorRoute.fill (b.Y main) (b.B main) q
abbrev sheet := b.port.output (b.fill main q)
abbrev cell (a c : (b.Y main).Row) := (b.B main).compare ((b.Y main).row q.source a) ((b.Y main).row q.target c)
abbrev entry (a c : (b.Y main).Row) := Solvable.reply b.act ((b.Y main).entries (b.sheet main q) a c)

theorem requests :
    (b.fill main q).requests b.port.f = (b.Y main).pairs.flatMap
      (fun p => (b.cell main q p.1 p.2).requests b.port.f) := by
  unfold fill VectorRoute.fill
  erw [Query.requests_substitute]
  unfold GI.Vector.Affine.Frame.Restriction.batch
  erw [GI.Tables.Collect.requests,List.flatMap_assoc]
  simp only [cell,Equations.Linear.compare,Query.requests_substitute]
  rfl

theorem log :
    (b.Y main).pairs.flatMap (fun p => b.port.log (b.cell main q p.1 p.2)) = b.port.log (b.fill main q) := by
  unfold Sweep.Port.log events
  erw [b.requests main]
  exact (List.flatMap_assoc ..).symm

theorem value (a c : (b.Y main).Row) :
    b.sheet main q (a,c) = b.port.output (b.cell main q a c) := by
  unfold sheet Sweep.Port.output fill cell VectorRoute.fill Equations.Linear.compare
  erw [Query.run_substitute,Query.run_substitute]
  exact GI.Tables.Collect.at_index _ _ _ _ ((b.Y main).covers a c)


theorem passes : Principal.test b.den b.b.i (b.Y main) (b.sheet main q) = true :=
  Principal.test_of_good b.den b.b.i _ _ q
    (VectorRoute.fill_exact (b.Y main) (b.B main) q b.port.f (b.x.a.checks _))

abbrev table := Principal.grid b.den b.b.i (b.Y main) (b.sheet main q) (b.passes main q)

theorem visible : GI.Vector.Homogeneous.Terminal.Visible
    (b.x.y.problem.denote.comp b.b.i.into) (b.table main q) :=
  Principal.grid_visible b.den b.b.i _ _ (b.passes main q)

theorem fits : (b.table main q).measure (presentation b.M) ≤ b.x.a.n :=
  (Principal.grid_measure b.den b.b.i _ _ (b.passes main q) b.b.bounds).trans b.grid

end SurveyJob

end GI.LogSquared.Wide.Wire.RelativeEntry
end
