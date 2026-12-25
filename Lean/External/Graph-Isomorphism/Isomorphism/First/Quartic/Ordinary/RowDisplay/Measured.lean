module

public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Side

@[expose] public section

/-!
# The two panels read from the measured source
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

namespace Instance

variable {b : Bool} (x : Instance b)

abbrev panel : Panel where
  d := x.d
  m := x.v.degree
  s := x.F.degree
  k := (x.source.layer b).count
  n := x.F.markCount b
  G := x.source.D
  Q := x.source.Q
  x := x.display

abbrev left := x.panel.side (x.s.left x.w)
abbrev right := x.panel.side (x.s.right x.w)

end Instance

namespace Measured

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
    (h : Measured Γ x) (o : First.Quartic.Inflation.Affine.Height.Operations)
include h o

theorem panel : Panel.Known Γ (fun i => (x i).panel) := by
  refine ⟨h.data.parameter,h.data.degree,h.top.degree,h.rows o,h.count o,
    h.data.roots,h.data.topRoots h.top,h.data.numbered h.top,h.marks o _ h.data.roots,?_,?_⟩
  · intro β Δ e inc
    have h' := h.weaken inc
    exact (visible_layers o).owner h'.data h'.top h'.scale h'.pointwise
  intro β Δ e inc
  have h' := h.weaken inc
  exact (visible_layers o).row h'.data h'.top h'.scale h'.pointwise

theorem left : Panel.Known Γ (fun i => (x i).left) :=
  (h.panel o).side (fun i => (x i).s.left (x i).w) h.data.left

theorem right : Panel.Known Γ (fun i => (x i).right) :=
  (h.panel o).side (fun i => (x i).s.right (x i).w) h.data.right

end Measured

end GI.Quartic.OrdinaryRAM.Regular.Rows

