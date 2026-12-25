module

public import Isomorphism.LogSquared.InductionRAM.Route
public import GIMachine.Quartic.Affine.Induced.Route
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Gather

@[expose] public section

/-! # Batched construction of the induced row table -/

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

variable (K : Cyclic.Block) (cv : CoverFacts) (pol : PolarFacts) (o : Origin u)
    (v w : u.M.V)

def batch := (Wide.Equations.pairs (last main r u).reps.length).flatMap
  (fun a => (atRow main r u K cv pol o v w a.1 a.2).1)

variable (K : Cyclic.Block) (cv : CoverFacts) (pol : PolarFacts)
    {z : α → Leaf j} (oz : ∀ i, Origin (z i)) (h : reading Γ z) (f : Renders)
    (v w : ∀ i, (z i).M.V) (hv : Word Γ (fun i => vector (z i) (v i)))
    (hw : Word Γ (fun i => vector (z i) (w i)))

include h in
theorem countRows : Num Γ (fun i => (last main r (z i)).reps.length) := by
  exact Induced.count h.data (fun i => (z i).view) (projected main r h)

include h hv hw f

theorem readCells :
    Batch.Pairs (n := fun i => (last main r (z i)).reps.length) Γ
      (fun i a b => (atRow main r (z i) K cv pol (oz i) (v i) (w i) a b).1)
      (fun i a b => Solvable.reply (leaf main r (z i)).u
        ((atRow main r (z i) K cv pol (oz i) (v i) (w i) a b).2.data)) := by
  intro β Δ e ρ he a b ha hb
  have d := h.change (Δ := Δ) e ρ he
  have q := projected main r d
  exact cell_played main r K cv pol (fun i => oz (e i)) d f _ _
    (Induced.row d.data (fun i => (z (e i)).view) q a ha (fun i => v (e i)) (hv.pull e ρ he))
    (Induced.row d.data (fun i => (z (e i)).view) q b hb (fun i => w (e i)) (hw.pull e ρ he))

theorem readBatch : Plays Γ (fun i => batch main r (z i) K cv pol (oz i) (v i) (w i))
    (fun i => GI.RAM.First.Quartic.Inflation.Affine.Seed.matrix (base main r (z i)).R
      (grid main r (z i) K cv pol (oz i) (v i) (w i))) := by
  apply (Plays.square (countRows main r h)
    (readCells main r K cv pol oz h f v w hv hw)).congr (fun _ => rfl)
  exact fun i => Batch.packed_grid (base main r (z i)).R
    (grid main r (z i) K cv pol (oz i) (v i) (w i)).cell

end Survey
end GI.LogSquared.CentralRAM
end
