module

public import Isomorphism.LogSquared.FrameRAM.LocalSiteReady
public import Isomorphism.LogSquared.FrameRAM.ProfileTurn

@[expose] public section

/-! # The product transition with all choices tied to the parent tables -/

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

structure Cross where
  v : Node
  r : ℕ
  W : ℕ
  u : ℕ
  sites : CoverTable v.v.P.I
  model : v.Model
  b : Inventory v.profile r W u
  main : CFSG
  cv : CoverFacts
  large : highThreshold ≤ r
  threshold : DualAxis.threshold ≤ v.z.t
  gap : v.StrictInput

namespace Cross
variable (c : Cross)

abbrev I := c.v.v.P.I
abbrev P := c.v.passiveImage
abbrev pass := c.v.passiveMap.rangeRestrict
abbrev A := named c.v.v.P.L c.v.v.q.incl
abbrev data := c.v.frameData c.b.recd
abbrev localAt (i : c.I) := c.b.decompose i c.main c.cv c.large
abbrev slot (i : c.I) := c.b.ready i c.main c.cv c.large
abbrev site (i : c.I) := (c.slot i).site
abbrev account (i : c.I) := (c.slot i).account
abbrev projection (i : c.I) := c.b.toImage i
abbrev actual (i : c.I) := (c.v.labels i).rangeRestrict
abbrev stripped (i : c.I) := (c.slot i).stripped
abbrev group := (gate c.site c.projection).ker
abbrev pool := allPassive c.site c.projection c.pass
abbrev axis := axisAt c.site c.projection
abbrev L := ↥(leaders c.axis)
abbrev names := Σ i, (c.slot i).J

instance finiteGroup : Finite c.v.H := Finite.of_injective _ c.v.faithful
instance finiteImage (i : c.I) : Finite (c.slot i).G :=
  Finite.of_surjective _ (c.slot i).onto

end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
