module

public import Isomorphism.LogSquared.CoordinateRAM.FullLineTape
public import Isomorphism.LogSquared.CoordinateRAM.RowTape

@[expose] public section

/-! # Translating the restricted line result in the given permutation action -/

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

theorem line_shift (g : (Native.original C c main a).group) :
    Adjusted.shift false m ((Codec.permutation m).put (u g.val))
      (lineOutput C c main a hs t q B (x.1, ((joined C c main).fixed a).act g⁻¹ x.2) u) =
        Solvable.reply (u.comp (Native.original C c main a).group.subtype)
          (linePiece C c main a hs t q B x g) :=
  shift_reply (u.comp (Native.original C c main a).group.subtype)
    (Native.cut C c main a).subtype g
    (linePart C c main a hs t q B x.1 (((joined C c main).fixed a).act g⁻¹ x.2)).answer

end Tape
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
