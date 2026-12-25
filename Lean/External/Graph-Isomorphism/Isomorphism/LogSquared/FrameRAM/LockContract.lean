module

public import Isomorphism.LogSquared.FrameRAM.LockJob

@[expose] public section

/-! # The reply type, dimension and action agree with the specified recursive problem -/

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

variable (q : z.Key) (v : Stacks.Host G)

abbrev site :=
  letI : ∀ i j, DecidableEq (Iso (z.d.stage z.H).D i j) := fun _ _ => Classical.typeDecidableEq _
  z.d.scheduled (z.d.stage z.H)
    (Sections.Scan.values N z.check z.ok z.s z.cap)
    (List.finRange (z.d.stage z.H).n) (Sections.Scan.representative N z.check z.ok z.s z.cap)
    (Sections.Scan.section_ok N z.check z.ok z.s z.cap z.top z.small) q

theorem specification :
    (z.child q v).node.solutions = (z.site q).request :=
  (z.child q v).solutions

theorem childSize :
    (z.child q v).node.v.d = (z.d.profile (z.d.stage z.H)).child q.val.1 :=
  z.d.degree z.H (z.source q) v (z.lift q) (z.matchRank q) (z.seeds (z.source q))

end Record
end Bands

end GI.LogSquared.FrameRAM
end
