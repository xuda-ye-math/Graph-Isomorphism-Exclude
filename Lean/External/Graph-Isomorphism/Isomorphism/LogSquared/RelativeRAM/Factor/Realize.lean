module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Rule

@[expose] public section

/-! # Identifying the computed rule with the prescribed letter action -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.RAM.First.Direct.Coordinate
open GI.Tables.Label GI.Tables.Label.Columns
open GI.RAM.First.Affine.Chart
open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
namespace Work
variable (z : Problem) (t : Request z)

namespace Chart
variable (c : Chart z t)


abbrev col (a : 1 < t.degree) := Labels.column (c.factor z t) (z.hd.trans z.x.hk) a

theorem realizes (a : 1 < t.degree) :
    Realizes (seed z t) (c.rule z t) (c.col z t a).points := by
  let w := seed z t
  let F := c.factor z t
  let j := c.e
  let v := c.large
  have : IsSimpleGroup (Alt c.m) := alternatingGroup.isSimpleGroup F.enough
  have : Group.IsPerfect (Alt c.m) := GI.Alternating.perfect F.enough
  let δ := Transport.action (part z t) F.coordinates
  intro g y
  let i := column y
  have hm := located w i g.val
  have htgt := Transport.target w j F.coordinates
    (Transport.split_iso_insert w j) (Letters.marker v) (Letters.marker_ne v) i _ g.val hm
  have hp := Transport.transport w j F.coordinates
    (Transport.split_iso_insert w j) (Letters.marker v) (Letters.marker_ne v) i _ g.val hm
  change tag (Letters.next v δ i g.val) (Letters.letter v δ i g.val (point y)) = _
  erw [Letters.next,Letters.letter,htgt,hp]
  rfl

end Chart
end Work

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
