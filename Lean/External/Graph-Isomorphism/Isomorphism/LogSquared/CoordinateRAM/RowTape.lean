module

public import GIReduce.LogSquared.Coordinates.RowAnswers
public import GIMachine.First.Adjusted.Shift
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-! # Translate the representative on the actual restricted answer tape -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native

open GI.RAM GI.RAM.First GI.RAM.First.Quartic.Inflation GI.Faithful GI.FiniteAlgebra.Dispatch
open GI.Tables

theorem shift_reply {m : ℕ} {G H : Type} [Group G] [Group H]
    (u : G →* Perm m) (f : H →* G) (g : G) (z : Answer H) :
    Adjusted.shift false m ((Codec.permutation m).put (u g)) (Solvable.reply (u.comp f) z) =
      Solvable.reply u (Result.shift f g z) := by
  refine (Adjusted.shift_eq (u g) false (z.map (GI.GeneratorCoset.project (u.comp f)))).trans ?_
  cases z with
  | none => rfl
  | some z =>
    change Meet.tag (some ⟨z.generators.map (u.comp f), u (f z.rep) * u g⟩) =
      Meet.tag (some ⟨(z.generators.map f).map u, u (f z.rep * g)⟩)
    rw [map_mul,List.map_map]
    rfl


open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
open Native.PreSource
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)
    [Fintype (Whole C c main (orbits C))]
    {n : ℕ} (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)
    (hd : N.dimension ≤ n) (t q : ℕ) (ht : 0 < t)
    (B : Requests C c main hs t q)

variable {m : ℕ} (u : (Native.original C c main a).group →* Perm m)

def singleBits (x : N.VectorPair) :=
  Solvable.reply (u.comp (Native.cut C c main a).subtype) (Native.PreSource.single C c main a hs hd t q B x)

theorem piece_bits (x : N.VectorPair) (g : (Native.original C c main a).group) :
    Adjusted.shift false m ((Codec.permutation m).put (u g))
      (singleBits C c main a hs hd t q B u (GI.Vector.Affine.Frame.Coordinate.Chart.back x g.val)) =
      Solvable.reply u (Native.PreSource.piece C c main a hs hd t q B x g) :=
  shift_reply u (Native.cut C c main a).subtype g
    (Native.PreSource.single C c main a hs hd t q B (GI.Vector.Affine.Frame.Coordinate.Chart.back x g.val))

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
