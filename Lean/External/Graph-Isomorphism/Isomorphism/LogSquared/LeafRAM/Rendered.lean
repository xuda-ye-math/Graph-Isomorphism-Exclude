module

public import Isomorphism.LogSquared.LeafRAM.Ports

@[expose] public section

/-! # From the original packet to the adaptive matching transcript -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback

namespace Session
variable {x : α → Session k}

theorem serve (render : RecoveryPlay.Renders)
    (h : Word Γ (fun i => expanded (x i).t.x.d (x i).t.toCompare.packet)) :
    Plays Γ (fun i => (x i).log main c pol)
      (fun i => Solvable.reply (x i).t.x.act (((x i).t.play main c pol).run (x i).f)) := by
  obtain ⟨data,l,r,_⟩ := Compare.readBoth main c pol (z := fun i => (x i).t.toCompare)
    (w := fun _ => []) h
  have input := Compare.readTable main c pol render (z := fun i => (x i).t.toCompare) h
  let y := fun i => (x i).channel main c pol
  exact (Lifted.runAtRequest (x := y) data.degree data.scale input
    (fun i => (x i).sound main c pol) (ports main c pol (x := x) data)).congr
    (fun i => (x i).calls main c pol) (fun i => (x i).result main c pol)

end Session

end GI.LogSquared.Wide.Wire.LeafPlay
end
