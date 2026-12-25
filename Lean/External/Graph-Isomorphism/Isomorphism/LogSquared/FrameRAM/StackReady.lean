module

public import Isomorphism.LogSquared.FrameRAM.StackMoves

@[expose] public section

/-! # Read all recursive linear and group data for a selected nonzero comparison -/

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
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue Multiplicity.via Multiplicity.tower
variable [∀ i, Finite (A i)] {N : ∀ i, Subgroup (G i)} [∀ i, (N i).Normal]
    (H : ∀ i, Motion.Law (M i).action.twist (N i))
    {u : ∀ i, Stacks.Host (G i)} (h : Access Γ d u)
    {j : ∀ i, Index (reducedBasis (d i).algebra)} (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, G i) (he : ∀ i, (d i).rankMatch (H i) (j i) (g i))
    (s : ∀ i, Seeds ((d i).locked (H i) (j i)))
include h hj

theorem Access.data (hg : Scan.Table Γ (fun i => (u i).act (g i)))
    (seeds : PermList Γ (fun i =>
      (s i).entries.map (fun v => (u i).act v.val))) :
    Node.Data Γ (fun i => ((d i).stacked (H i) (j i) (u i) (g i) (he i) (s i)).node) :=
  stackedData (M := M) (P := fun i => (d i).stage (H i)) (d := d)
    (j := fun i => (d i).position (H i) (j i))
    (h.band.atSlot H h.algebra hj) g he
    (fun i => (u i).atGroup ((d i).locked (H i) (j i)) (s i))
    h.source (h.carried g hg) h.degree seeds (h.movements H hj g he s)

end Bands

end GI.LogSquared.FrameRAM
end
