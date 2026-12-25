module

public import Isomorphism.LogSquared.CoordinateRAM.PointFirstRead
public import GIReduce.LogSquared.Positions.ChartSelect
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Convert
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Block
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Calls

@[expose] public section

/-! # Keep positions distinct from regular points in the selection descent -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates
open GI.Position.Equalizer GI.RAM.ShortRead GI.RAM.QuarticProjection
attribute [local instance] pointType
variable (a : PointBoard) [Fintype a.I] {r : ℕ}
    (h : LinearLayout a.A a.w a.u r a.p) {S : Type} [Group S] [DecidableEq S]
    (η : S →* a.D.lifted.ambient) (hi : Function.Injective η)

def scene : SelectionRAM.Scene where
  S := S
  finiteS := Finite.of_injective _ hi
  G := a.D.Base
  X := a.X
  P := a.D.lifted.Point
  w := a.D.lifted.action.comp η
  faithful := placed_injective a.D η hi
  d := a.places
  R := positioned a.D η hi
  b := a.points.length
  v := a.ordered.symm
  t := r^2
  local_bound := placed_size a.D η h

abbrev pass (s : List S) : SelectionRAM.Pass := ⟨scene a h η hi,s⟩

theorem action (g : S) :
    (scene a h η hi).u g = Lift.block (Fintype.card a.X) a.points.length
      (a.visibleOuter (η g),a.fullAction (η g)) := by
  change EqualizerRAM.cover a.places (positioned a.D η hi) a.ordered.symm g = _
  unfold positioned
  rw [EqualizerRAM.cover_restrict]
  rfl

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
