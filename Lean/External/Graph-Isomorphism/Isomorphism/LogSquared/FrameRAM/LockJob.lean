module

public import Isomorphism.LogSquared.FrameRAM.LockBand
public import Isomorphism.LogSquared.FrameRAM.ScheduleKeys

@[expose] public section

/-! # The exact stacked child for each attached request -/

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


omit [Finite G] in
abbrev indices := Index (reducedBasis z.d.algebra)

abbrev unplace (i : Fin (z.d.stage z.H).n) : z.indices := by
  dsimp +instances only [Data.stage, presentation, FieldAction.install] at i
  exact i

abbrev Key : Type := by
  let P := z.d.stage z.H
  let _ : ∀ i j, DecidableEq (Iso P.D i j) := fun _ _ => Classical.typeDecidableEq _
  exact Blocks.Key P.D (Sections.Scan.values N z.check z.ok z.s z.cap) (z.d.profile P)
    (List.finRange P.n)

variable (q : z.Key)

abbrev source : z.indices := z.unplace q.val.1
abbrev target : z.indices := z.unplace q.val.2.1
abbrev lift : G := Sections.Scan.representative N z.check z.ok z.s z.cap q.val.2.2

theorem matchRank : z.d.rankMatch z.H (z.source q) (z.lift q) := by
  let _ : ∀ i j, DecidableEq (Iso (z.d.stage z.H).D i j) := fun _ _ => Classical.typeDecidableEq _
  exact z.d.scheduled_rank (z.d.stage z.H) (Sections.Scan.values N z.check z.ok z.s z.cap)
      (List.finRange (z.d.stage z.H).n) (Sections.Scan.representative N z.check z.ok z.s z.cap)
      (Sections.Scan.section_ok N z.check z.ok z.s z.cap z.top z.small) q

variable (v : Stacks.Host G)

def child : Stacks.Call :=
  z.d.stacked z.H (z.source q) v (z.lift q) (z.matchRank q) (z.seeds (z.source q))


end Record
end Bands

end GI.LogSquared.FrameRAM
end
