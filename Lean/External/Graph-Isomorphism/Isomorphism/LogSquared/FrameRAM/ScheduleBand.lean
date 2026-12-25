module

public import Isomorphism.LogSquared.FrameRAM.LockJob

@[expose] public section

/-! # List and name the scheduled keys of the installed grade -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue
variable {N : Subgroup G} [N.Normal] [Finite A]

namespace Record
variable [Finite G] {b : ℕ} (z : Record M N b)

local notation "P" => z.d.stage z.H
local notation "C" => Sections.Scan.values N z.check z.ok z.s z.cap

abbrev read (g : G ⧸ N) := Sections.Scan.representative N z.check z.ok z.s z.cap g
abbrev scanned := tails N z.check z.ok z.s z.cap

def requests : List z.Key :=
  letI : ∀ i j, DecidableEq (Iso (P).D i j) := fun _ _ => Classical.typeDecidableEq _
  (calls (P).D (C) (z.d.profile (P)) (List.finRange (P).n)).attach

def name (v : Stacks.Host G) (q : z.Key) :=
  Schedule.code (fun g => v.act (z.read g)) q.val

abbrev row (r t : Fin (P).n) :=
  letI : ∀ i j, DecidableEq (Iso (P).D i j) := fun _ _ => Classical.typeDecidableEq _
  reps (P).D r t (C)

abbrev chosen (r t : z.indices) :=
  @Readings.selected _ _ (Classical.typeDecidableEq _)
    (reading z.d.algebra z.H r t) z.scanned

omit [Finite G] in
theorem row_eq (r t : Fin (P).n) :
    (z.row r t).map z.read = z.chosen (z.unplace r) (z.unplace t) := by
  dsimp +instances only [row, read, chosen, unplace, Data.stage, presentation,
    FieldAction.install, reading, center, motion, scanned]
  have m := @Readings.lifted _ _ N _ z.check z.ok z.s z.cap _ _ _ _
    (center z.d.algebra z.H) (z.unplace r) (z.unplace t) (Classical.typeDecidableEq _)
  dsimp +instances only [unplace, Data.stage, presentation, center, motion, FieldAction.install] at m
  exact m

end Record
end Bands

end GI.LogSquared.FrameRAM
end
