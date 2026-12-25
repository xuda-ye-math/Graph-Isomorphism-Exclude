module

public import Isomorphism.LogSquared.CoordinateRAM.PointActualReply

@[expose] public section

/-! # Keep the action and its dependent answer together across changes of context -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}


structure DispatchRow where
  board : PointBoard
  answer : board.Reply

namespace DispatchRow

def enc (d : DispatchRow) := Solvable.reply d.board.lower d.answer

structure Link (d : DispatchRow) (x : PointBoard) (n : ℕ) (s : Bits) : Prop where
  same : x = d.board
  width : d.board.s.length = n
  code : d.enc = s

def Readable (Γ : Formula.Context α) (d : α → DispatchRow) : Prop :=
  PointBoard.Report Γ (fun i => (d i).board) (fun i => (d i).answer)

theorem read {d : α → DispatchRow} {x : α → PointBoard} {n : α → ℕ} {s : α → Bits}
    (e : ∀ i, Link (d i) (x i) (n i) (s i)) (h : PointBoard.LocalTests Γ x)
    (k : Num Γ n) (r : Readable Γ d) : Word Γ s := by
  obtain rfl : x = (fun i => (d i).board) := funext fun i => (e i).same
  exact (h.probes.tests.observe (k.congr fun i => (e i).width.symm) r).congr fun i => (e i).code

end DispatchRow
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


def delivery : DispatchRow :=
  ⟨board C c main a hs, raisedAnswer C c main a hs t q B x⟩

theorem delivery_link :
    DispatchRow.Link (delivery C c main a hs t q B x) (chosenBranch C c main a hs).board
      (generatorsAt C c main a n).length (atlasReply C c main a hs t q B x) :=
  ⟨chosen_board C c main a hs,board_count C c main a hs,
    loweredAnswer C c main a hs t q B x⟩

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
