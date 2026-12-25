module

public import Isomorphism.LogSquared.CentralRAM.Ready
public import Isomorphism.LogSquared.RecoveryRAM.Visible
public import Isomorphism.LogSquared.InternalRows
public import GIReduce.Bound.LogSquared.Central.Terminal

@[expose] public section

/-! # The terminal restriction supplies the exact chart input -/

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
set_option maxHeartbeats 650000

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
variable (cv : CoverFacts) (pol : PolarFacts) (o : Origin u)

theorem ends : Central.Ends main (compact main r u) := ⟨B main r u,(ready_ok main r u).1,rfl⟩

def chart : ChiefJob where
  d := u.d
  p := u.p
  P := u.P
  s := u.m
  N := (leaf main r u).M
  act := (leaf main r u).u
  view := (leaf main r u).view
  D := D main r u
  main := main
  covers := cv
  polar := pol
  size := u.N + (leaf main r u).M.dimension
  dimension := Nat.le_add_left _ _
  slots := source_slots (D main r u) main (origin main r u o)

variable {v : α → Leaf j} (ov : ∀ i, Origin (v i)) (h : reading Γ v)
include h

theorem shown : ChartData Γ (fun i => chart main r (v i) cv pol (ov i)) :=
  ⟨h.degree,h.scale, (Problem.read (fun i => (v i).toProblem) h.payload).1.add
      (inputs main r h).data.dimension,(inputs main r h).data,series main r h⟩

theorem render (f : Renders) (x : ∀ i, (leaf main r (v i)).M.VectorPair)
    (ha : Word Γ (fun i => vector (leaf main r (v i)) (x i).source))
    (hb : Word Γ (fun i => vector (leaf main r (v i)) (x i).target)) :
    GI.RAM.First.Quartic.Inflation.Affine.Terminal.Rendered Γ
      (fun i => (leaf main r (v i)).u) (fun i => (leaf main r (v i)).M.gens)
      (fun i => (chart main r (v i) cv pol (ov i)).input (x i)) :=
  f (fun i => chart main r (v i) cv pol (ov i)) (shown main r cv pol ov h) x ha hb

end Survey

end GI.LogSquared.CentralRAM
end
