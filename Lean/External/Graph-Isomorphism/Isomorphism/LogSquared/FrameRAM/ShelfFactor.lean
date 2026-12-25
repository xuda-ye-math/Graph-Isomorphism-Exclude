module

public import Isomorphism.LogSquared.FrameRAM.ShelfActual

@[expose] public section

/-! # Identify the installed arrow with the center action of its canonical lift -/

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
local notation "R" => Multiplicity.realizeOn M (P) z.d.basis
local notation "L" => Sections.Scan.representative N z.check z.ok z.s z.cap
local notation "B" => z.d.profile (P)


omit [Finite A] in
theorem read_eq (g : G ⧸ N) : QuotientGroup.mk' N (z.read g) = g :=
  Sections.Scan.section_ok N z.check z.ok z.s z.cap z.top z.small g

theorem liftedAction (g : G ⧸ N) (r : Fin (P).n) :
    (motion z.d.algebra z.H).action.act (z.unplace r) (QuotientGroup.mk' N (z.read g)) =
      z.unplace ((P).D.W.act r g) := by
  rw [z.read_eq]
  dsimp +instances only [Data.stage, unplace, presentation, motion, FieldAction.install] at r ⊢

theorem liftedArrow (g h : G ⧸ N) (r t : Fin (P).n) :
    equalAt z.d.algebra z.H (z.unplace r) (z.unplace t) (z.read g) (z.read h) =
      (readArrow (P).D r t g = readArrow (P).D r t h) := by
  rw [equalAt,z.read_eq,z.read_eq]
  dsimp +instances only [Data.stage, unplace, presentation, center, motion, FieldAction.install] at r t ⊢

end Record
end Bands

end GI.LogSquared.FrameRAM
end
