module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutRegion

@[expose] public section

/-! # Number the masked permutation and the discarded fiber on the original sites -/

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

open GI.Position.Equalizer GI.Position.Batches GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.First.Quartic.LabelScheme GI.RAM.QuarticProjection
open GI.RAM.First.Affine.Chart
attribute [local instance] pointType ambientEq
namespace CutRow
variable {b : α → CutRow}

section
variable (v : CutRow) (k : v.a.Place)

abbrev label := v.a.D.lifted.color (v.atPlace k)
abbrev letter := v.a.D.lifted.letter (v.label k)
def rest := (v.a.D.lifted.fiber (v.label k) \ v.field).map
  (Ordered.number v.a.places).toEmbedding

theorem rest_card :
    (v.rest k).card = (v.a.D.lifted.fiber (v.label k) \ v.field).card :=
  Finset.card_map _

theorem rest_iff (j : v.a.Place) :
    j ∈ v.rest k ↔ v.label j = v.label k ∧ v.atPlace j ∉ v.field := by
  have eq : (Ordered.number v.a.places) (v.atPlace j) = j :=
    (Ordered.number v.a.places).apply_symm_apply j
  rw [rest,Finset.mem_map]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain rfl : x = v.atPlace j := (Ordered.number v.a.places).injective (h.trans eq.symm)
    rwa [Finset.mem_sdiff,Layout.mem_fiber] at hx
  exact fun h => ⟨v.atPlace j,by rw [Finset.mem_sdiff,Layout.mem_fiber]; exact h,eq⟩

abbrev inclusion := onBatch v.a.D (namedMap v.a.D v.a.upper.subtype) v.k
abbrev turnAt (g : v.stab) := v.a.visibleOuter (v.inclusion g)

abbrev masked (g : v.stab) := (Ordered.number v.a.places).permCongr
  (CutTest.piece v.a.D.lifted v.field v.inclusion
    (GI.LogSquared.Positions.Mixed.Chart.stable v.a.D (namedMap v.a.D v.a.upper.subtype) v.k) g (v.atPlace k))

theorem masked_apply (g : v.stab) (j : v.a.Place) :
    v.masked k g j =
      if v.atPlace j ∈ v.field ∧ v.label j = v.label k then v.turnAt g j else j := by
  have e : v.atPlace j ∈ v.field ∩ v.a.D.lifted.fiber (v.label k) ↔
      v.atPlace j ∈ v.field ∧ v.label j = v.label k := by
    rw [Finset.mem_inter,Layout.mem_fiber]
  change Ordered.number v.a.places (mask _ _ _ (v.atPlace j)) = _
  split
  · rename_i h
    rw [mask_in _ (e.mpr h)]
    rfl
  rename_i h
  rw [mask_out _ (mt e.mp h)]
  exact (Ordered.number v.a.places).apply_symm_apply j

end

end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
