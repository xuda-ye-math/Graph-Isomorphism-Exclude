module

public import Isomorphism.LogSquared.FrameRAM.ShelfMerge

@[expose] public section

/-! # A complete search table from the actual certified archive -/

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


def book (v : Stacks.Host G) (t : z.Ledger) : Shelf.Book := by
  let _ : ∀ i j, DecidableEq (Iso (P).D i j) := fun _ _ => Classical.typeDecidableEq _
  refine {
    F := ZMod p
    H := G ⧸ N
    G := G
    m := (P).n
    D := (P).D
    «P» := (B)
    τ := (L)
    n := v.degree
    act := v.act
    table := z.entries t
    moves := ?_
    complete := ?_ }
  · intro a ha
    have h := List.mem_map_of_mem (f := Prod.fst) ha
    rw [(z.valid t).1] at h
    exact rep_hits (P).D _ _ (C) _
      ((calls_iff (P).D (C) (B) (List.finRange (P).n) a.1.1 a.1.2.1 a.1.2.2).mp h).2.2.2
  · exact fetch_some (P).D (C) (B) (List.finRange (P).n) (QuotientGroup.mk' N)
      (bandAction M).spaces ((R).parts (piece M M.left)) ((R).parts (piece M M.right))
      (z.entries t) (Sections.Scan.all N z.check z.ok z.s z.cap z.top z.small)
      List.mem_finRange (z.valid t)

end Record
end Bands

end GI.LogSquared.FrameRAM
end
