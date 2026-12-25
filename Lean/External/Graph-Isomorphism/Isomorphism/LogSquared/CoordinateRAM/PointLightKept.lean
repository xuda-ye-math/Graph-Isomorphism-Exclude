module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightPresentation

@[expose] public section

/-! # Recognize the retained positions including small residual letter fibers -/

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

namespace CutRow
variable {b : α → CutRow}


open GI.Position.Equalizer GI.Position.WreathAction

theorem retained_iff (v : CutRow) (k : v.a.Place) :
    v.atPlace k ∈ v.a.D.lifted.kept v.field ↔
      v.atPlace k ∉ v.field ∧ ¬(v.letter k ∧ ¬5 ≤ (v.rest k).card) := by
  rw [Layout.mem_kept,rest_card,not_and,not_not]

theorem Display.retained (h : Display Γ b) (c : Colors Γ (fun i => (b i).a))
    (k : ∀ i, (b i).a.Place) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => bit ((b i).atPlace (k i) ∈ (b i).a.D.lifted.kept (b i).field)) := by
  let P : α → Prop := fun i => (b i).letter (k i)
  let e := @Subtype.val α P
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have l : Num Γ (fun i => bit (P i)) :=
    c.marked (e := id) ⟨id,fun _ _ => rfl⟩ k hk
  have z := (h.pull inc).countRest (c.pull inc) (fun i => k (e i))
    (hk.weaken inc) (fun i => i.property)
  have bad := PointBoard.guarded (P := P) (Q := fun i => ¬5 ≤ ((b i).rest (k i)).card)
    l (bit_not (Selector.leBit (Num.const _ 5) z))
  exact (bit_and (bit_not (h.fieldBit k hk)) (bit_not bad)).congr fun i =>
    congrArg bit (propext ((b i).retained_iff (k i)).symm)

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
