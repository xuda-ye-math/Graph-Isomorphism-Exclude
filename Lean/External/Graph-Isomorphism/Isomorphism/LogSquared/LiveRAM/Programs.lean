module

public import Isomorphism.LogSquared.LiveRAM.Active

@[expose] public section

/-! # Three concrete components of the ordinary network -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track CompactPlay
variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A D : Monomial) (a b : ℕ)
    (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
    (z : x.OrdinaryAt depth)
local notation "N" => netAt (networks main cov pol B r A D a b) x h
local notation "go" => ordinaryCalls N h z
local notation "fee" => Cost.workFee x.j b

theorem room : Top.requirement depth ≤ CompactPlay.width := by unfold CompactPlay.width Top.span; omega
theorem allow : Equations.tablePower depth ≤ CompactPlay.width := (Top.weaker depth).trans room

abbrev cellWork := Equations.topWork r CompactPlay.width (budget b) (Top.localWork depth r CompactPlay.width (budget b))
abbrev cellCount := Equations.topCalls r CompactPlay.width (Top.localCalls r CompactPlay.width)

def vectorsAt : Active.Linear z go x.hd 0 (Cost.workFee x.j (cellWork r b))
    (Cost.limit x.j (cellCount r)) :=
  GI.LogSquared.Wide.Principal.install main A D breadth le_rfl fee r CompactPlay.order (pay b x)
    allow Stages.linear go

def seedsAt : Active.TablesAt z (Top.policy A D) x.hd CompactPlay.width (Early.sources depth CompactPlay.width) 0
    (Cost.workFee x.j (cellWork r b)) (Cost.limit x.j (cellCount r)) :=
  Active.tables main A D breadth le_rfl fee r CompactPlay.order (pay b x) allow
    (Top.installed main z A D breadth le_rfl fee r CompactPlay.order (pay b x) room x.hd cov pol le_rfl)

def pairsAt : Equations.PairCases z (Top.policy A D) x.hd CompactPlay.width (Early.sources depth CompactPlay.width) 0
    (Cost.workFee x.j (VectorRoute.vectorWork depth r CompactPlay.width (budget b)
      (Top.cost depth r CompactPlay.width (budget b))))
    (Cost.limit x.j (Equations.topCalls r CompactPlay.width (Hierarchy.exponent r CompactPlay.width 0))) :=
  VectorRoute.pairs main z A D breadth le_rfl fee r CompactPlay.order (pay b x) allow x.hd
    (Top.leaf main z A D breadth le_rfl fee r CompactPlay.order (pay b x) room x.hd cov pol)

end GI.LogSquared.Wide.Wire.LivePlay
end
