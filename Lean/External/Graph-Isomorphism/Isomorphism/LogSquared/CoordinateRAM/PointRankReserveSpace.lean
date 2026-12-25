module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankAdmissible

@[expose] public section

/-! # An observable polynomial bound on every descendant capacity -/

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
open Node.Local PrefixRead Node.Cascade
open ListedPair.Strata ListedPair.Strata.Layout

theorem scopeNum (h : Displayed Γ q) (hr : ∀ i, limit < (q i).r) :
    ∃ B E, Num Γ B ∧ Num Γ E ∧ ∀ i, ((q i).scope (B i) (E i)).Sound (q i).firstPage := by
  have f := panelReserve h hr
  obtain ⟨B,b,hb⟩ := grant h.field.prime f
  have y := (visiblePage h hr).funds
  have n : Num Γ (fun i => max (B i) (q i).firstPage.root.N) :=
    (b.iteLe y y b).congr fun _ => Nat.max_def.symm
  obtain ⟨t,ht,w⟩ := f.space
  refine ⟨B,_,b,(Cap.fixed_power ht roomRate).mul n,fun i => (q i).initialSound (hb i) ?_⟩
  have le : 1 ≤ limit := large_positive (le_max_right _ _)
  have l : 2 ≤ (q i).radius :=
    (Nat.succ_le_of_lt (le.trans_lt (hr i))).trans (le_max_left _ _)
  have r := room_bound (W := (q i).family.widthSum) l
  rw [Nat.mul_comm roomRate,pow_mul] at r
  exact Nat.mul_le_mul_right _ (r.trans (Nat.pow_le_pow_left (w i) _))

theorem areaBound {s : Scope} {b y : Page} (h : s.admits b y) :
    y.space ≤ b.space + Archive.roomFor s.E := by
  rcases h with rfl | ⟨a,rfl,hn,_⟩
  · exact Nat.le_add_right _ _
  exact hn.space.trans (Nat.le_add_left _ _)

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
