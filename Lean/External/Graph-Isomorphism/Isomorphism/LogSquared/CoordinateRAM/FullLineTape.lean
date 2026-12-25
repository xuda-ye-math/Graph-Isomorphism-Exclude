module

public import Isomorphism.LogSquared.CoordinateRAM.PointOutput
public import GIReduce.LogSquared.Coordinates.LineCosets
public import Isomorphism.LogSquared.CoordinateRAM.CorrectionLink

@[expose] public section

/-! # Projective comparisons on any pair of row coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)
    [Fintype (Whole C c main (orbits C))] {n : ℕ}
    (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)
    (t q : ℕ) (B : PreSource.Requests C c main hs t q)
    (x : (joined C c main).W a × (joined C c main).W a)

open Native.PreSource


variable {m : ℕ} (u : N.G →* Perm m) (view : Affine.Descent.View N u)

def linePart (v z : (joined C c main).W a) :
    Dispatch.Result (LineCorrection.lines (restrictedAction C c main a) v z) 0
      (ticket C c main a (n := n) t q) :=
  Native.lineAt C c main a (PreSource.ready C c main hs a)
    (PreSource.supplied C c main hs a) (PreSource.chartsAt C c main hs a) (B a) v z

theorem linePart_word : lineOutput C c main a hs t q B x u =
    Solvable.reply (restrictedPerm C c main a u)
      (linePart C c main a hs t q B x.1 x.2).answer := rfl

def allLines :=
  LineCorrection.full ((joined C c main).fixed a) (Native.cut C c main a) x.1 x.2
    (representativesAt C c main a n) (PreSource.searched C c main a hs).1.covers
    (linePart C c main a hs t q B x.1)

def linePiece (g : (Native.original C c main a).group) :=
  Dispatch.Result.shift (Native.cut C c main a).subtype g
    (linePart C c main a hs t q B x.1 (((joined C c main).fixed a).act g⁻¹ x.2)).answer

theorem line_merge :
    (allLines C c main a hs t q B x).answer =
      GI.GeneratorCoset.merge ((representativesAt C c main a n).map
        (linePiece C c main a hs t q B x)) :=
  LineCorrection.full_answer ((joined C c main).fixed a) (Native.cut C c main a) x.1 x.2
    (representativesAt C c main a n) (PreSource.searched C c main a hs).1.covers
    (linePart C c main a hs t q B x.1)

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
