module

public import Isomorphism.LogSquared.FrameRAM.ShelfActual

@[expose] public section

/-! # Decode the exact merged coset as a solution on the two slices -/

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


open Coupling

abbrev labels := {g : G | M.slices.act (slice M.band M.left) g = slice M.band M.right}

abbrev reduced :=
  letI := z.eqG
  z.domain.reduce (smallGenerators N z.check z.ok z.s z.cap)

omit [Finite A] in
theorem reduced_eq : listGroup z.reduced = (QuotientGroup.mk' N).ker := by
  let _ := z.eqG
  rw [reduced,z.domain.reduce_eq,(smallGenerators_spec N z.check z.ok z.s z.cap z.top z.small).1,
    QuotientGroup.ker_mk']

def sliceReply (t : z.Ledger) (f : ∀ q : Pair G, q.Reply) :
    Stack.Reply (labels (M := M)) := by
  let _ := z.eqG
  let _ : ∀ i j, DecidableEq (Iso (P).D i j) := fun _ _ => Classical.typeDecidableEq _
  have e := hits_encoded (P).D (QuotientGroup.mk' N) (bandAction M).spaces
    ((R).parts (piece M M.left)) ((R).parts (piece M M.right)) _ _ _
    (Multiplicity.encodeBand M (R))
  let r := GI.LogSquared.Positions.Mixed.Blocks.merge (P).D (C) (B) (List.finRange (P).n) (QuotientGroup.mk' N)
    (bandAction M).spaces ((R).parts (piece M M.left)) ((R).parts (piece M M.right))
    (z.entries t) (Sections.Scan.all N z.check z.ok z.s z.cap z.top z.small)
    List.mem_finRange (z.valid t) ((R).parameters (piece M M.left) (piece M M.right))
    z.reduced (L) z.reduced_eq (Sections.Scan.section_ok N z.check z.ok z.s z.cap z.top z.small)
    f z.domain
  exact ⟨r.answer,r.sound.trans e,r.short⟩

end Record
end Bands

end GI.LogSquared.FrameRAM
end
