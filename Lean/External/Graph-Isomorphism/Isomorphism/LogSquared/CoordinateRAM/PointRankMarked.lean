module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankModel

@[expose] public section

/-! # Locate the batch mask in the original point numbering -/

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

open PrefixRead BranchPlan.Reached GI.LogSquared.Positions

theorem markedBit (h : Displayed Γ q) (B : ∀ i, Finset (q i).node.v.P.I)
    (mask : Node.Mask Γ (fun i => (q i).node) (fun i => (q i).sitesAt) B)
    (c : ∀ i, (q i).a.Cell) (hc : Located Γ (fun i => (q i).a) c) :
    Num Γ (fun i => bit ((q i).marked (B i) (c i))) := by
  let n := fun i => (q i).sitesAt.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hb := mask inc Sigma.snd (Num.finIndex Γ n)
  have ha : Num (Γ.bindFin n) (fun z => ((q z.1).a.numberAt
      ((q z.1).sitesAt.get z.2).val).val) := h.board.names.heavyList.entries
  exact bit_exists (q := fun i j => (q i).sitesAt.get j ∈ B i ∧
    ((q i).a.numberAt ((q i).sitesAt.get j).val).val = (c i).1.val)
    h.board.names.heavyList.count (bit_and hb (bit_eq_num ha (hc.site.liftFin n)))

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
