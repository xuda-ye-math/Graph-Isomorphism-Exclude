module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Address
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Sources

@[expose] public section

/-!
# The attachment as a masked chart

We use the same chart interface as in the preliminary actions. The
base roots are copied in the order of the labels. This order, and
not a newly chosen enumeration, determines both masks and slots.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

open GI.Abelian.Types GI.Abelian.Types.Masking GI.Abelian.Types.Projection.Rows
open GI.Abelian.Preliminary
open AttachRAM.Segments

namespace Query

variable (q : Query) (h : q.a.gate) (c : GeneratorCoset q.Top)

abbrev X := ChartRAM.Query.ofChart (q.C h) (q.L h) (q.basis h)
  q.Top.subtype q.j.measure q.fiberRoots.length (q.normalized h c)

abbrev place := q.chart.rangeRestrict.comp q.lines.separately

theorem chartRoots_eq : (q.C h).roots = (units (labels q.a) q.fiberRoots).map q.place := by
  change (q.copies q.fiberRoots).map q.chart.rangeRestrict = _
  simp only [copies,insertAll,units,List.map_flatMap,List.map_map]
  rfl

set_option maxHeartbeats 800000 in
theorem chartMask : (q.X h c).MaskSpec where
  order := rfl
  roots := by
    change (q.C h).roots.length = (labels q.a).length * q.fiberRoots.length
    rw [q.chartRoots_eq,List.length_map,units_length]
  clip b z := by
    have hr := q.chartRoots_eq h
    have e : (q.C h).clip = clip (q.C h).view.ρ (List.finRange q.chartDegree) q.place
        (labels q.a) q.fiberRoots := rfl
    dsimp only [X,ChartRAM.Query.ofChart,ChartRAM.Query.masks]
    change q.a.labels → Bool at b
    change ↥q.Cover at z
    rw [e]
    unfold GI.Abelian.Types.Masking.clip
    erw [ChartRAM.mask_pairs (labels q.a) q.fiberRoots q.place b,hr]
    rfl

theorem chartSource : (q.X h c).Source :=
  ⟨q.chartMask h c,(q.roster h).chartGens_eq q.rowView,q.Top.subtype_injective⟩

theorem chartView_eq : (q.C h).view.ρ.toPerm = q.Cover.subtype :=
  (q.roster h).chart_view q.rowView

theorem slot_label (i : q.a.labels) : slot (q.C h) (some i) = label q.a i + 1 := rfl

theorem owner_left (i : Fin q.dimension) :
    slot (q.C h) ((q.L h).owner (Fin.castAdd (q.count*q.width) i)) = 0 := by
  change slot (q.C h) (Ownership.owner (D := fun _ => Fin q.width)
    (rowNumbering q.a.labels q.dimension q.width)
    (rowNumbering q.a.labels q.dimension q.width (.inl i))) = 0
  rw [Ownership.owner_left]
  rfl

theorem owner_right (i : Fin q.count) (j : Fin q.width) :
    slot (q.C h) ((q.L h).owner (cell q.dimension i j)) = i.val + 1 := by
  rw [q.cell_eq]
  change slot (q.C h) (Ownership.owner (D := fun _ => Fin q.width)
    (rowNumbering q.a.labels q.dimension q.width)
    (rowNumbering q.a.labels q.dimension q.width (.inr ⟨q.position i,j⟩))) = _
  rw [Ownership.owner_right,q.slot_label,q.label_position]

end Query

end GI.Quartic.Large.Linear.Jobs.Join
