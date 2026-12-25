module

public import Isomorphism.LogSquared.CoordinateRAM.CorrectionPack

@[expose] public section

/-! # Identify the corrected bit string with the actual restricted answer -/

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


variable {m : ℕ} (u : N.G →* Perm m) (view : Affine.Descent.View N u)
    (x : N.VectorPair)


theorem pack_bits :
    let z := pack C c main a hs t q B u view x
    Solvable.reply z.act z.answer =
      singleBits C c main a hs hd t q B (u.comp (Native.original C c main a).group.subtype) x :=
  congrArg (Solvable.reply (restrictedPerm C c main a u))
    (pack_answer C c main a hs hd t q B u view x)

end Tape

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

def correction (y : ChiefJob) (i : Index y) (x : y.N.VectorPair) :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  Tape.pack y.D y.covers y.main (atRow y i) (slots y) scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y))
    y.act y.view x

theorem correction_eq (y : ChiefJob) (i : Index y) (x : y.N.VectorPair) :
    let z := correction y i x
    Solvable.reply z.act z.answer = localBits y i x := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact Tape.pack_bits y.D y.covers y.main (atRow y i) (slots y) (dimension y)
    scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y))
    y.act y.view x

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
