module

public import Isomorphism.First.Quartic.Ordinary.RowLayer.Numbering
public import Isomorphism.First.Quartic.Ordinary.RowLayer.Interface
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Result

@[expose] public section

/-!
# The kernel orbit system for a measured stage

Group elements are stored as permutations of the original carrier.
Only the auxiliary action on positions is used to form the orbits.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

namespace Instance

variable {b : Bool} (x : Instance b)

abbrev orbitView : Atom.View where
  G := x.source.D
  X := Fin x.v.degree
  D := x.v.base.domain.restrict x.source.D
  n := x.v.degree
  e := Equiv.refl _
  order := by
    change (List.finRange x.v.degree).map id = _
    rw [List.map_id]

theorem orbitView_act : x.orbitView.act = x.source.cover := by
  apply MonoidHom.ext
  intro g
  change (Equiv.refl _).permCongrHom ((RightAction.ofPerm x.source.cover).toPerm g) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

abbrev system : Orbits.System where
  v := x.orbitView
  n := x.F.positionCount b
  ρ := x.source.positions b
  U := x.source.S
  normal := x.source.top.normal_ker
  gens := x.source.kernelList
  generates := x.source.kernel_eq

end Instance

theorem Data.system {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
    (h : Data Γ x) (t : Layers.TopData Γ (fun i => (x i).F))
    (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations) :
    Orbits.Known Γ (fun i => (x i).system) := by
  refine ⟨h.degree,RowMarks.count h.given hp o b,?_,?_⟩
  · apply Word.congr (h.kernelList t)
    intro i
    change _ = (Codec.permutation _).list.put
      ((x i).source.kernelList.map (x i).orbitView.act)
    rw [(x i).orbitView_act]
    rfl
  intro β Δ e inc g hg
  have hv : Layers.Given Δ (fun j => (x (e j)).layer) :=
    ⟨h.parameter.weaken inc,h.measure.weaken inc,h.packet.weaken inc⟩
  have ha : Scan.Table Δ (fun j => (g j).val.val) := by
    apply Word.congr hg
    intro j
    change (Codec.permutation _).put ((x (e j)).orbitView.act (g j)) = _
    rw [(x (e j)).orbitView_act]
    rfl
  apply Word.congr (RowMarks.positions hv (fun j => hp (e j)) o (fun j => (g j).val) ha b)
  intro j
  change _ = (Codec.permutation _).put
    ((RightAction.ofPerm (((x (e j)).F.numberedPositions b).comp
      (x (e j)).source.D.subtype)).toPerm (g j))
  rw [RightAction.toPerm_ofPerm]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.Rows

