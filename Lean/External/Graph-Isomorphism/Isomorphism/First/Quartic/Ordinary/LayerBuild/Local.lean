module

public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Steps
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import GIMachine.Quartic.Affine.Twisted.Result
public import Isomorphism.Quartic.Affine.Norm.Program

@[expose] public section

/-!
# Closing the algebraic transitions

The selector uses the verified finite-field norm routine. Restriction
and restoration use the original faithful permutation action.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.HeaderScale machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Faithful GI.Faithful.Inflated GI.Vector.Affine


open GI.RAM.Quartic.Nonunit

theorem implementation {k : ℕ} {A : Family k} (a : SmallProgram A)
    {E : Rule} (e : Effective E) : Implements (rules A E) :=
  implement (twisted_of normPreimageCompiler) evaluates a e

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
