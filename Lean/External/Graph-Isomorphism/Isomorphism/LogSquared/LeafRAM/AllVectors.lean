module

public import Isomorphism.LogSquared.LeafRAM.PairBounds

@[expose] public section

/-! # Uniform transport on arbitrary pairs of vectors of the given leaf -/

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

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback
open GI.RAM.First.Quartic.Inflation.Affine.Induced


def AllVectors (k : ℕ) : Prop :=
  ∃ (p : Program) (a b : ℕ), ∀ u : Pair k,
    ∃ z : u.x.N.Clipped,
      answers z.data = {g | u.x.N.action.act g u.v = u.w} ∧
      RunsIn p u.input (Solvable.reply u.x.act z.data)
        (LogSquaredBudget a b u.input.length u.x.d)

include main c pol in
theorem all_vectors (k : ℕ) (build : RecoveryPlay.Renders)
    {l : ℕ} (S : Explicit.Wire.Service (l+1)) : AllVectors k := by
  let d := fun u : Pair k => u.x.d
  let w := Pair.work (k := k) main c pol
  have bound : Paid w d (fun u => (w u+2)^11) :=
    ((Paid.input _ _).add (Paid.const _ _ 2)).pow 11
  have price : Paid w d (Pair.price main c pol S) := ⟨S.a,13*S.b,fun _ => le_rfl⟩
  obtain ⟨P,a,b,run⟩ := controller (N := Pair.size) (W := w) (d := d)
    (P := S.code) (l := l) (body := Pair.body) (out := Pair.reply main c pol S)
    (log := fun u => (u.solve main c pol S).1)
    (fun z => Pair.play main c pol S build (z := z))
    (fun _ => le_rfl) (Pair.body_le main c pol) (Pair.paid main c pol build k)
    (Pair.callCount main c pol S k) bound price (Pair.questions main c pol S)
    (Pair.child main c pol S)
  exact ⟨P,a,b,fun u => ⟨(u.solve main c pol S).2,u.exactness main c pol S,run u⟩⟩

end GI.LogSquared.Wide.Wire.LeafPlay
end
