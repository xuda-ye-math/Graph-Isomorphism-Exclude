module

public import Isomorphism.LogSquared.FrameRAM.ScheduleArchive

@[expose] public section

/-! # A displayed block table with its quotient lifts and ordering guarantees -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay
open Blocks
namespace Shelf

structure Book where
  F : Type
  [field : Field F]
  H : Type
  [groupH : Group H]
  G : Type
  [group : Group G]
  m : ℕ
  D : Centers F H (Fin m)
  [testEq : ∀ i j, DecidableEq (Iso D i j)]
  P : Shape (Fin m)
  τ : H → G
  n : ℕ
  act : G →* Perm n
  table : Blocks.Table (Fin m) H G
  moves : ∀ a ∈ table, D.W.act a.1.1 a.1.2.2 = a.1.2.1
  complete : ∀ i j g, D.W.act i g = j → P.run i j →
    ∃ z, fetch D table i j g = some z

namespace Book
attribute [instance] field groupH group testEq
variable (c : Book)

abbrev Item := Request (Fin c.m) c.H × Option (GeneratorCoset c.G)
abbrev reply := Solvable.reply c.act
abbrev perm (g : c.H) := c.act (c.τ g)
def code (a : c.Item) :=
  Replay.wrap (Schedule.code c.perm a.1) ++ c.reply a.2

abbrev destination (g : c.H) (i : Fin c.m) := c.D.W.act i g

def matchAt (g : c.H) (i j : Fin c.m) (a : c.Item) :=
  decide (a.1.1 = i ∧ a.1.2.1 = j ∧ readArrow c.D i j a.1.2.2 = readArrow c.D i j g)

theorem found (g : c.H) (i j : Fin c.m)
    (hit : c.destination g i = j) (run : c.P.run i j) :
    ∃ a, c.table.find? (c.matchAt g i j) = some a :=
  c.complete i j g hit run

end Book
end Shelf

end GI.LogSquared.FrameRAM
end
