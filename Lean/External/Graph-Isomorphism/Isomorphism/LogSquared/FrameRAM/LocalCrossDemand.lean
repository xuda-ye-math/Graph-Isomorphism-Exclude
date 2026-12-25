module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossVisible
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutSupply

@[expose] public section

/-! # Decode the actual inherited labels and coefficients at a large active node -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
open ListedPair.Strata.Layout Cascade Cascade.Dual GI.Position.Batches.Mixed
open GI.Service Support
variable {g : α → Control} {N : α → ℕ}
  {a : α → Node} {j : ∀ i, Trail (g i).root.a (a i)} {p : ∀ i, (a i).Model}
  {d : stock g a} (h : Retained Γ g a j p d)
  (main : CFSG) (cv : CoverFacts) (pro : ∀ i, Scope.Supply (g i) (N i))
  (gap : ∀ i, (a i).StrictInput)

def request (i : α) : Cross where
  v := a i
  r := (g i).x.r
  W := (g i).x.W
  u := (g i).x.u
  sites := ⟨orders (r := roots g) j i,h.localBase.entry.full i,h.localBase.entry.distinct i⟩
  model := p i
  b := d i
  main := main
  cv := cv
  large := (pro i).large
  threshold := by rw [(j i).limits]; exact (pro i).cutoff
  gap := gap i

theorem requested : Visible Γ (request h main cv pro gap) :=
  ⟨h.localBase.entry,h.access,h.funds⟩

theorem inheritedThin (i : α) : (request h main cv pro gap i).v.Thin :=
  (h.fits i).history.thin (pro i).thin
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
