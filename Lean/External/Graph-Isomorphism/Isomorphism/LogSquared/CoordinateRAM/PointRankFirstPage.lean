module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankWidthBudget
public import Isomorphism.LogSquared.CoordinateRAM.PointRankUniform
public import Isomorphism.LogSquared.FrameRAM.CascadeDualTerminal

@[expose] public section

/-! # The original query is its own initial page -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport GI.LogSquared.Positions.Mixed.Passive
open GI.LogSquared.Positions.Mixed.Passive.DualAxis GI.LogSquared.FrameRAM
attribute [local instance] rowBase rowTower

attribute [local instance] Node.restrict GI.LogSquared.FrameRAM.Node.tower Node.coeffAlg Node.coeffTower Node.oppTower

open GI.LogSquared.Positions GI.LogSquared.FrameRAM.Node.Cascade.Dual
open Node.Local PrefixRead

open Node.Cascade
variable (t : Query)

def ledger : Node.Trail.Ledger t.node :=
  ⟨t.sitesAt,suborder_distinct _ _,[()],t.world,t.room,t.book⟩

def firstPage : Page where
  root := ⟨t.node,t.ledger,Node.Cascade.radius t.node t.ledger,Nat.le_add_left _ _,fun _ => True⟩
  rate := t.rate
  chart := []

variable (h : Displayed Γ q) (hr : ∀ i, limit < (q i).r)
include h hr

theorem basePage : Node.Trail.Base Γ (r := fun i => (q i).node) (fun i => (q i).ledger) :=
  ⟨entry h hr,passiveUnit q,cuts h,roomReady h,bookRead h⟩

theorem visiblePage : Node.Cascade.Visible Γ (fun i => (q i).firstPage.root) :=
  ⟨basePage h hr,fun _ _ _ _ _ => trivial,fun _ _ _ _ _ => trivial,
   Or.inl ⟨threshold,fun i => (q i).firstThreshold⟩,radius_num (basePage h hr)⟩

theorem pageExhibit {F : α → Page → Prop} (ok : ∀ i, F i (q i).firstPage) :
    Exhibit Γ (controls (F := F) (fun i => (q i).firstPage) ok) (fun i => (q i).inventory) :=
  ⟨visiblePage h hr,Word.const Γ (Driver.frame []),panelReserve h hr,loaded h,
    fun i => (q i).inventoryCost⟩

theorem pageSpace : Num Γ (fun i => (q i).firstPage.space) :=
  (Num.const Γ (Driver.frame []).length).add (visiblePage h hr).room_num

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
