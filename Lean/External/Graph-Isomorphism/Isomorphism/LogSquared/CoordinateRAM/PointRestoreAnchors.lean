module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreCuts
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Outside

@[expose] public section

/-! # Locate the fixed light anchors in the original point order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Positions.Mixed.Chart GI.RAM.ShortRead
attribute [local instance] pointType
variable {x : α → PointBoard}
open GI.RAM.First.Quartic.LabelScheme GI.Position.Equalizer

variable (d : Names Γ x)
    (U : Word Γ (fun i => Codec.nat.list.put ((x i).positions.map
      (fun k => ((x i).ordered.symm ((x i).D.lifted.identityPoint k)).val))))
include d U

abbrev anchorRank (a : PointBoard) (k : a.X) :=
  (a.ordered.symm (a.D.lifted.identityPoint k)).val

theorem lightMarks :
    Word Γ (fun i => Codec.nat.list.put
      ((x i).lights.map fun k => anchorRank (x i) k.val)) := by
  let l := fun i => (x i).lights
  let m := fun i => (l i).length
  let f := fun i (k : (x i).LightSite) => anchorRank (x i) k.val
  have hn : Num Γ m := d.lightList.count
  have hj : Num (Γ.bindFin m) (fun t => ((x t.1).numberAt ((l t.1).get t.2).val).val) :=
    d.lightList.entries
  have hw := (U.liftFin m).field (hj.add (Num.const _ 1))
  have values : Num (Γ.bindFin m) (fun t => f t.1 ((l t.1).get t.2)) := by
    apply hw.congr
    intro t
    let a := x t.1
    let k := ((l t.1).get t.2).val
    let y := a.positions.map (anchorRank a)
    have hlt : (a.numberAt k).val < y.length := by
      unfold y
      rw [List.length_map]
      exact (Ordered.index a.places k).isLt
    change field (Codec.nat.put y.length ++ fields y) ((a.numberAt k).val+1) = _
    rw [field_succ,field_fields y _ hlt]
    unfold y at hlt ⊢
    rw [List.getElem_map]
    exact congrArg (anchorRank a) ((Ordered.number a.places).symm_apply_apply k)
  have hf := Restrict.map_fields_word (l := l) (f := f) hn values
  apply (hn.put.append hf).congr
  intro i
  change _ = Codec.nat.put ((l i).map (f i)).length ++ _
  rw [List.length_map]
  rfl

abbrev fixedLights (a : PointBoard) (I : Finset a.LightSite) :=
  (a.lights.filter fun k => decide (k ∉ I)).map (anchor a.D)

omit d U in
theorem complement_filter {X : Type} [Fintype X] [DecidableEq X] (l : List X) (I : Finset X) :
    (l.filter fun z => decide (z ∈ Iᶜ)) = l.filter fun z => decide (z ∉ I) := by
  simp only [Finset.mem_compl]

theorem outsideMarks {I : ∀ i, Finset (x i).LightSite} (s : LightMask Γ x I) :
    Word Γ (fun i => Codec.nat.list.put
      ((fixedLights (x i) (I i)).map fun p => ((x i).ordered.symm p).val)) := by
  apply (Prime.select_values (A := fun i => (x i).lightDeck) (Prime.complement s)
    (fun i k => anchorRank (x i) k.val) (lightMarks d U)).congr
  intro i
  simp only [fixedLights,GI.Tables.Subset.Domain.inside,List.map_map,lightDeck,lightPlaces]
  erw [complement_filter]
  rfl

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
