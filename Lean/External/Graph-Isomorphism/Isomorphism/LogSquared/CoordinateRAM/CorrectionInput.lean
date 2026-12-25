module

public import GIReduce.LogSquared.Coordinates.NativeProjective
public import Isomorphism.LogSquared.CoordinateRAM.CorrectionBranches
public import Isomorphism.LogSquared.CoordinateRAM.SignalAction

@[expose] public section

/-! # The projective answer that feeds the scalar correction in a branch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
open Native.PreSource GI.FiniteAlgebra.Transport
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)
    [Fintype (Whole C c main (orbits C))]
    {n : ℕ} (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)
    (hd : N.dimension ≤ n) (t q : ℕ) (ht : 0 < t)
    (B : Requests C c main hs t q)


abbrev restrictedAction :=
  ((joined C c main).fixed a).comap (Native.cut C c main a).subtype

abbrev value (v : N.V) := GenuineRow.sample (joined C c main) a v

def projective (x : N.VectorPair) :
    Dispatch.Result (LineCorrection.lines (restrictedAction C c main a)
      (value C c main a x.source) (value C c main a x.target)) 0
      (ticket C c main a (n := n) t q) :=
  Native.lineAt C c main a (PreSource.ready C c main hs a)
    (PreSource.supplied C c main hs a) (PreSource.chartsAt C c main hs a) (B a)
    (value C c main a x.source) (value C c main a x.target)

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
