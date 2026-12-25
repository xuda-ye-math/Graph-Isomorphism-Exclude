module

public import Isomorphism.LogSquared.CoordinateRAM.PointNative

@[expose] public section

/-! # Restore projective answers using the tested action and the projected result -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

theorem restore (p : α → AtlasPort) {m : α → ℕ}
    (s : ∀ i, List (Perm (m i))) (b r : α → Bits)
    (hm : Num Γ m) (hs : PermList Γ s) (h : Tests Γ x) (hb : Word Γ b)
    (eqs : ∀ i, (x i).s.length = (s i).length)
    (em : ∀ i, (p i).m = m i) (en : ∀ i, (p i).n = (x i).degree)
    (es : ∀ i, (Codec.permutation (p i).m).list.put (p i).start =
      (Codec.permutation (m i)).list.put (s i))
    (et : ∀ i, (Codec.permutation (p i).n).list.put (p i).across =
      (Codec.permutation (x i).degree).list.put (x i).moves)
    (eb : ∀ i, (p i).projected = b i) (er : ∀ i, (p i).output = r i) :
    Word Γ r :=
  AtlasPort.transport p s (fun i => (x i).moves) b r hm h.degree hs
    (h.moves (hs.count.congr fun i => (eqs i).symm)) hb em en es et eb er

end PointBoard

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

def sourceMoves := (generatorsAt C c main a n).map (u.comp (original C c main a).group.subtype)

theorem source_count :
    (board C c main a hs).s.length = (sourceMoves C c main a (n := n) u).length :=
  (board_count C c main a hs).trans (List.length_map _).symm

include view in
theorem source_encoding :
    (Codec.permutation (returnPort C c main a hs t q B x).m).list.put
      (returnPort C c main a hs t q B x).start =
      (Codec.permutation m).list.put (sourceMoves C c main a (n := n) u) :=
  port_start C c main a (ready C c main hs a) (PreSource.supplied C c main hs a)
    (PreSource.chartsAt C c main hs a) (B a)
    x.1
    x.2 u view

theorem moves_encoding :
    (Codec.permutation (returnPort C c main a hs t q B x).n).list.put
      (returnPort C c main a hs t q B x).across =
      (Codec.permutation (board C c main a hs).degree).list.put (board C c main a hs).moves :=
  rfl

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
