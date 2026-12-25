module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepGrid
public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepIndex
public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameClose

@[expose] public section

/-! # Connect the moving step to one numbered local table entry -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

variable (y : ChiefJob) (i : Index y) (g : Tape.Element (ambientBoard y i))
    (x : (tensorGrid y i g).X) (hx : Placed y i (gridSlot y i g x))
local notation "a₀" => siteOf y i (routeBlock y i g x hx)
local notation "v₀" => passage y i g x hx

abbrev repAt : Block y i :=
  @Tape.repBlock _ _ _ _ _ _ y.D _ _ y.covers y.main (atRow y i)
    (Fintype.ofFinite _) _ (slots y) ⟨x,hx⟩

abbrev cellCount (b : Block y i) :=
  (Tape.blockListAt y.D y.covers y.main (atRow y i) b).length

abbrev cellWidth (b : Block y i) := Tape.blockWidth y.D y.covers y.main (atRow y i) b

abbrev cellAt (b : Block y i) := Tape.blockEntry y.D y.covers y.main (atRow y i) b

local notation "b₀" => repAt y i g x hx
theorem stepReading
    (m : Fin ((ambientBoard y i).locals a₀).length)
    (hm : g.val.base (g.val.outer a₀) = (((ambientBoard y i).locals a₀).get m).val)
    (r : Fin (v₀).target.m) (s : Fin (v₀).source.m) :
    ∃ k : Fin (cellCount y i b₀),
      ∃ t u : Fin (cellWidth y i b₀), k.val = m.val ∧ t.val = r.val ∧ u.val = s.val ∧
        (v₀).target.rep.repr ((v₀).step ((v₀).source.rep s)) r = cellAt y i b₀ k t u := by
  revert g
  delta passage paths gridSlot Placed MovesHere tensorGrid ambientBoard siteOf routeBlock
    movableIndex repAt cellCount cellWidth cellAt Tape.rowFamily id
  with_reducible_and_instances
    exact @Tape.stepGrid _ _ _ _ _ _ y.D _ _ y.covers y.main (atRow y i)
      (Fintype.ofFinite _) _ (slots y) _ (slotOrder_spec y)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
