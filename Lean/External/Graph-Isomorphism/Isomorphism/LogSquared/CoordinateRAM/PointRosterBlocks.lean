module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterSwaps
public import Isomorphism.LogSquared.CoordinateRAM.PointRosterCycles

@[expose] public section

/-! # Assemble the permutation generators of one occupied fiber -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
namespace RosterRead

theorem kind (c : CutRow.Colors Γ x) (z : ∀ i, (x i).X) (hz : Known Γ x z) :
    Num Γ (fun i => bit (letter (x i) (z i))) := by
  apply (c.marked (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => (x i).numberAt (z i)) hz).congr
  exact fun i => congrArg (fun k => bit (letter (x i) k)) ((x i).axis_siteOf (z i))

theorem outerGenerators (h : Lengths Γ x) (c : CutRow.Colors Γ x) (s : CutRow.SameColors Γ x)
    (z : ∀ i, (x i).X) (hz : Known Γ x z) :
    PermList Γ (fun i => ((x i).D.lifted.fiberList ((x i).A.color (z i)) (x i).positions).map
      (x i).fullAction) := by
  let P := fun i => letter (x i) (z i)
  apply cases_word (P := P) (kind c z hz)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact cycles (h.pull inc) (fun j => z (e j)) (fun j => j.property)
      (readFiber (h.pull inc) (s.pull inc) (fun j => z (e j)) (hz.weaken inc))
  · let e := @Subtype.val α (fun i => ¬ P i)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact swaps (h.pull inc) (fun j => z (e j)) (fun j => j.property)
      (readFiber (h.pull inc) (s.pull inc) (fun j => z (e j)) (hz.weaken inc))

end RosterRead
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
