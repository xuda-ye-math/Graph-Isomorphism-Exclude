module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutMerge

@[expose] public section

/-! # The stored entry is the ordered merge of its actual dispatches -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

variable (a : PointBoard) [Fintype a.I]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel a.A F V) {r n : ℕ} (h : LinearLayout a.A a.w a.u r a.p) (main : CFSG)
    (b : Basis (Fin n) F V) (v z : V)

variable (src : Source a.D M h a.s v z) (t : a.upper) (k j : a.ShortRow r)

def cutRow : CutRow := ⟨a,r,h.slots,k⟩

def sectionResult (q : GeneratorCoset a.fixedGroup) : Option (GeneratorCoset a.fixedGroup) :=
  let packets := installed a.D M h a.s v z (route a.D M h a.s v z src)
  let undoName := undo a.D a.upper.subtype a.upper.subtype_injective h a.sources a.sources_top
  (dispatch a.D (namedMap a.D a.upper.subtype) (a.D.context M) v z t.val k j q undoName
    (inputs a.D M a.s v z packets t k j q)).run (onAmbient a.D h a.s)

theorem saved_merge :
    a.savedCells M h v z src t k j =
      GeneratorCoset.merge (((a.cutRow h k).branches j).map
        (a.sectionResult M h v z src t k j)) := by
  unfold savedCells fill GI.LogSquared.Positions.Mixed.Chart.cell
  erw [assemble_run]
  rfl

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
