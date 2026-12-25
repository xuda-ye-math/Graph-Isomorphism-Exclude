module

public import Isomorphism.LogSquared.CoordinateRAM.AtlasNative
public import GIMachine.Quartic.Affine.Entry.Numbered

@[expose] public section

/-! # Read the source list in its input order and project through both maps -/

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

abbrev observedAction :=
  ((chartPerm C c main a hs D).comp D.projection).comp (chartGroup C c main a hs D).subtype

theorem port_projected :
    (linePort C c main a hs T D ans v z).projected =
      Solvable.reply (observedAction C c main a hs D) (ans v z).answer :=
  (reply_one (chartPerm C c main a hs D) D.projection _).trans
    (reply_one _ (chartGroup C c main a hs D).subtype _)

theorem port_across :
    (linePort C c main a hs T D ans v z).across =
      ((original C c main a).joint c main (orbits C) _ hs).map (chartPerm C c main a hs D) :=
  rfl

variable {m : ℕ} (u : N.G →* Perm m) (view : Affine.Descent.View N u)

include view in
theorem port_start :
    (Codec.permutation (Fintype.card P)).list.put (linePort C c main a hs T D ans v z).start =
      (Codec.permutation m).list.put ((generatorsAt C c main a n).map
        (u.comp (original C c main a).group.subtype)) := by
  have h := view.size
  subst m
  have he := view.numbered_eq
  subst u
  apply congrArg (Codec.permutation (Fintype.card P)).list.put
  change (Transport.asMembers _ (generatorsAt C c main a n) hs).map
    ((original C c main a).originalPerm c main (orbits C)) = _
  rw [Transport.asMembers,List.map_map]
  exact List.attach_map_val (l := generatorsAt C c main a n)
    (f := N.numbered.toPerm.comp (original C c main a).group.subtype)

include view in
theorem port_finish :
    (linePort C c main a hs T D ans v z).output =
      Solvable.reply ((u.comp (original C c main a).group.subtype).comp (cut C c main a).subtype)
        (lineAt C c main a hs T D ans v z).answer := by
  have h := view.size
  subst m
  have he := view.numbered_eq
  subst u
  rfl

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
