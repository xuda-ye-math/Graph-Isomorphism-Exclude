module

public import GIReduce.LogSquared.Coordinates.RowGather
public import GIReduce.LogSquared.Coordinates.PreSourceLeaf

@[expose] public section

/-! # Exact ordered merge of corrected, shifted branch answers -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace PreSource
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)
    [Fintype (Whole C c main (orbits C))]
    {n : ℕ} (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)
    (hd : N.dimension ≤ n) (t q : ℕ) (ht : 0 < t)
    (B : Requests C c main hs t q)

abbrev restrictedQuery := corrected C c main a _ (supplied C c main hs a)
  (chartsAt C c main hs a) t q hd (B a)

def single (x : N.VectorPair) :=
  GenuineRow.item (joined C c main) a (cut C c main a)
    (restrictedQuery C c main a hs hd t q B) x

theorem answer_eq (x : N.VectorPair) :
    (solve C c main a hs hd t q ht B
      (GenuineRow.sample (joined C c main) a x.source)
      (GenuineRow.sample (joined C c main) a x.target)).answer =
      GeneratorCoset.merge ((representativesAt C c main a n).map fun g =>
        Dispatch.Result.shift (cut C c main a).subtype g
          (single C c main a hs hd t q B (Frame.Coordinate.Chart.back x g.val))) :=
  GenuineRow.gather_items (joined C c main) a (cut C c main a)
    (restrictedQuery C c main a hs hd t q B) x _ (searched C c main a hs).1.covers

def piece (x : N.VectorPair) (g : (original C c main a).group) :=
  Dispatch.Result.shift (cut C c main a).subtype g
    (single C c main a hs hd t q B (Frame.Coordinate.Chart.back x g.val))

theorem piece_eq (x : N.VectorPair) (g : (original C c main a).group) :
    piece C c main a hs hd t q B x g =
      Dispatch.Result.shift (cut C c main a).subtype g
        (single C c main a hs hd t q B (Frame.Coordinate.Chart.back x g.val)) := rfl

theorem fixed_eq (x : N.VectorPair) :
    GenuineRow.fixed (joined C c main)
      (fun j => solve C c main j hs hd t q ht B) x a =
    GeneratorCoset.merge ((representativesAt C c main a n).map
      (piece C c main a hs hd t q B x)) :=
  answer_eq C c main a hs hd t q ht B x

end PreSource

end GI.LogSquared.Coordinates.Native
end
