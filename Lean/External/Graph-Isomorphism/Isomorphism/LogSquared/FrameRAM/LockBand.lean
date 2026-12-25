module

public import Isomorphism.LogSquared.FrameRAM.LockTicket

@[expose] public section

/-! # A single enumeration supplies the slots, kernels and sites of the grade -/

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


structure Record (M : Layer A (ZMod p) G) (N : Subgroup G) [N.Normal] (b : ℕ) where
  d : Data M
  H : Law M.action.twist N
  check : G → Bool
  ok : ∀ g, check g = true ↔ g ∈ N
  s : List G
  cap : ℕ
  top : listGroup s = ⊤
  small : N.index ≤ cap
  period : GI.LogSquared.Positions.Discrepancy.Periods (G ⧸ N) b
  Y : Type
  [finiteY : Fintype Y]
  [eqY : DecidableEq Y]
  [eqG : DecidableEq G]
  domain : GI.Service.Domain G Y

namespace Record
attribute [instance] finiteY eqY
variable [Finite G] {b : ℕ} (z : Record M N b)

def showGrade : Sections.Presentation M b := by
  let _ := z.eqG
  exact (z.d.coordinates (z.d.stage z.H) z.check z.ok z.s z.cap z.top z.small).install
    z.domain z.top z.small z.period

abbrev atSlot (r : Index (reducedBasis z.d.algebra)) : z.showGrade.I :=
  z.d.position z.H r

abbrev seeds (r : Index (reducedBasis z.d.algebra)) : Seeds (z.d.locked z.H r) :=
  lockSeeds z.showGrade (z.atSlot r)

end Record
end Bands

end GI.LogSquared.FrameRAM
end
