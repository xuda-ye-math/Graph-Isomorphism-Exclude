module

public import Isomorphism.LogSquared.CoordinateRAM.AtlasViews

@[expose] public section

/-! # The chart observations are independent of the pair except for the reply -/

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
    (hs : listGroup (generatorsAt C c main a n) = cut C c main a)
    (T : Extension C c main a hs) (D : atlasAt C c main a hs) {b : ℕ}
    (ans : Replies C c main a hs T D b) (v z : (joined C c main).W a)

def chartSize := (ChartNumber.rows (tableAt C c main a hs) D.chart D.positionOrder).length

def chartMoves :=
  ((original C c main a).joint c main (orbits C) _ hs).map (chartPerm C c main a hs D)

def observedBits :=
  Solvable.reply (observedAction C c main a hs D) (ans v z).answer

theorem port_degree : (linePort C c main a hs T D ans v z).n = chartSize C c main a hs D := rfl

theorem port_moves : (Codec.permutation (linePort C c main a hs T D ans v z).n).list.put
      (linePort C c main a hs T D ans v z).across =
    (Codec.permutation (chartSize C c main a hs D)).list.put (chartMoves C c main a hs D) := rfl

theorem port_bits : (linePort C c main a hs T D ans v z).projected =
    observedBits C c main a hs T D ans v z :=
  port_projected C c main a hs T D ans v z

end Tape

namespace AtlasPort
variable (x : α → AtlasPort) {m n : α → ℕ}
    (s : ∀ i, List (Perm (m i))) (t : ∀ i, List (Perm (n i)))
    (b r : α → Bits)

theorem transport (hm : Num Γ m) (hn : Num Γ n)
    (hs : PermList Γ s) (ht : PermList Γ t) (hb : Word Γ b)
    (em : ∀ i, (x i).m = m i) (en : ∀ i, (x i).n = n i)
    (es : ∀ i, (Codec.permutation (x i).m).list.put (x i).start =
      (Codec.permutation (m i)).list.put (s i))
    (et : ∀ i, (Codec.permutation (x i).n).list.put (x i).across =
      (Codec.permutation (n i)).list.put (t i))
    (eb : ∀ i, (x i).projected = b i) (er : ∀ i, (x i).output = r i) :
    Word Γ r := by
  apply Word.congr _ er
  apply read x
  · exact hm.congr (fun i => (em i).symm)
  · exact hn.congr (fun i => (en i).symm)
  · exact Word.congr hs fun i => (es i).symm
  · exact Word.congr ht fun i => (et i).symm
  · exact hb.congr fun i => (eb i).symm

end AtlasPort

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
