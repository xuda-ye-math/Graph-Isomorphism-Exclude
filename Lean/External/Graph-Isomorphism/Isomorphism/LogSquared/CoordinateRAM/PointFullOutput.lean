module

public import Isomorphism.LogSquared.CoordinateRAM.PointSectionTables

@[expose] public section

/-! # Read the observed result from the full lifted action on ordered cells -/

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

def rawMoves (a : PointBoard) := (a.D.raised a.s).map a.fullAction

end PointBoard

namespace DispatchRow

def lifted (d : DispatchRow) := Solvable.reply d.board.faithfulAction d.answer

theorem input {d : α → DispatchRow} {x : α → PointBoard} {n : α → ℕ} {s : α → Bits}
    (e : ∀ i, Link (d i) (x i) (n i) (s i)) (h : PointBoard.CoverTests Γ x) (k : Num Γ n) :
    PointBoard.CoverTests Γ (fun i => (d i).board) ∧
      PermList Γ (fun i => (d i).board.rawMoves) := by
  obtain rfl : x = (fun i => (d i).board) := funext fun i => (e i).same
  exact ⟨h,h.raised (k.congr fun i => (e i).width.symm)⟩

theorem supply {d : α → DispatchRow}
    (h : PointBoard.CoverTests Γ (fun i => (d i).board))
    (m : PermList Γ (fun i => (d i).board.rawMoves))
    (v : Word Γ (fun i => (d i).lifted)) : Readable Γ d :=
  PointBoard.concreteReport (x := fun i => (d i).board) (z := fun i => (d i).answer)
    h.toLengths m v

end DispatchRow

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
