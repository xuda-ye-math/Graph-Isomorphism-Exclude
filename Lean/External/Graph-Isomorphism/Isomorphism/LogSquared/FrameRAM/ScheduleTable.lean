module

public import Isomorphism.LogSquared.FrameRAM.ScheduleShift
public import Isomorphism.LogSquared.FrameRAM.ScheduleSaved

@[expose] public section

/-! # The restored rows form an exact table on the entire scheduled set -/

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

abbrev Ledger := Query.Saved z.send id z.requests

abbrev entries (t : z.Ledger) : Blocks.Table (Fin (P).n) (G ⧸ N) G :=
  t.data.map fun q => (q.1.val,q.2)

def Valid (m : Blocks.Table (Fin (P).n) (G ⧸ N) G) :=
  letI : ∀ i j, DecidableEq (Iso (P).D i j) := fun _ _ => Classical.typeDecidableEq _
  Exact (P).D (C) (B) (List.finRange (P).n) (QuotientGroup.mk' N) (bandAction M).spaces
    ((R).parts (piece M M.left)) ((R).parts (piece M M.right)) m

theorem valid (t : z.Ledger) : z.Valid (z.entries t) := by
  let _ : ∀ i j, DecidableEq (Iso (P).D i j) := fun _ _ => Classical.typeDecidableEq _
  have h := Sections.Scan.section_ok N z.check z.ok z.s z.cap z.top z.small
  exact archive_exact (P).D (C) (B) (List.finRange (P).n) (QuotientGroup.mk' N) (L) (bandAction M).spaces
    ((R).parts (piece M M.left)) ((R).parts (piece M M.right))
    h (z.d.refit (P) (C) (List.finRange (P).n) (L) h) t

end Record
end Bands

end GI.LogSquared.FrameRAM
end
