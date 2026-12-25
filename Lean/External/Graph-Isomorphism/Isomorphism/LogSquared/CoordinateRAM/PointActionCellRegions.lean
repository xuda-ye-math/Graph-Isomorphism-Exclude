module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionCellCases

@[expose] public section

/-! # Reduce the exact entry computation to moving blocks and retained letters -/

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

theorem placedTest : ReadRegion Placed := by
  intro α Γ y h i hi x hx
  exact mobileBit h i hi x hx

theorem lineTest : ReadRegion OnLine := by
  intro α Γ y h i _ x hx
  exact scalarBit h x hx

theorem allCells (m : CellRead Placed) (p : CellRead Retained) :
    CellRead (fun _ _ _ => True) := by
  have d : CellRead OffLine := cellCases placedTest
    (fun _ _ _ _ h => h) (fun _ _ _ u v => ⟨v,u⟩) m p
  intro α Γ y
  exact cellCases (P := fun _ _ _ => True) lineTest (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) scalarEntries d y

theorem localFromCells (a : CellRead (fun _ _ _ => True)) : LocalQueries := by
  intro α Γ y h i hi cut g hg hn z β Δ e inc x hx r hr s hs
  let v := fun b => gridSlot (y (e b)) (i (e b)) (g (e b)) (x b)
  have hv : SlotKnown Δ (fun b => y (e b)) v :=
    Num.congr hx fun b => slot_index (y (e b)) (i (e b)) (g (e b)) (x b)
  exact a _ (h.pull e inc) (fun b => i (e b)) (hi.weaken inc) (cut.weaken inc)
    (fun b => g (e b)) (hg.pull inc) (fun b => hn (e b)) x hv (fun _ => trivial) r hr s hs

theorem renderCells (m : CellRead Placed) (p : CellRead Retained)
    (q : SolverInputs) : JobTape.ReadsObserved :=
  renderLocal (localFromCells (allCells m p)) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
