module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowLayer.Result

@[expose] public section

/-!
# Measured source data under changes of context

The source and the top list are read from the stored root word.
The same data remain available while traversing a list of generators,
or after restricting to one of the two possible reply tags.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

structure Measured {α : Type} (Γ : Formula.Context α) {b : Bool} (x : α → Instance b) : Prop where
  data : Data Γ x
  top : Layers.TopData Γ (fun i => (x i).F)
  scale : Num Γ (fun i => Timing.work (x i).d)
  pointwise : ∀ i, FrameTable.Pointwise (x i).F

namespace Measured

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}

variable (h : Measured Γ x)
include h

set_option maxHeartbeats 800000 in
theorem weaken {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Measured Δ (fun j => x (e j)) := by
  have g := h.data
  exact ⟨⟨g.parameter.weaken inc,g.degree.weaken inc,g.measure.weaken inc,
    g.packet.weaken inc,Word.weaken g.slice inc,Word.weaken g.source inc,
    Word.weaken g.left inc,Word.weaken g.right inc,Word.weaken g.offset inc⟩,
    h.top.pull e inc.port inc.value,h.scale.weaken inc,fun j => h.pointwise (e j)⟩

theorem liftFin (n : α → ℕ) :
    Measured (Γ.bindFin n) (fun j => x j.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem reindex {β : Type} (e : β → α) :
    Measured (Γ.reindex e) (fun j => x (e j)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

variable (o : First.Quartic.Inflation.Affine.Height.Operations)
include o

theorem count : Num Γ (fun i => (x i).F.markCount b) :=
  (visible_marks o).markCount h.data h.top h.scale h.pointwise

theorem rows : Num Γ (fun i => ((x i).source.layer b).count) :=
  (visible_layers o).rowCount h.data h.top h.scale h.pointwise

theorem marks (l : ∀ i, List (x i).source.D)
    (hl : PermList Γ (fun i => (l i).map (x i).act)) :
    PermList Γ (fun i => (l i).map ((x i).source.projection b).points) := by
  let n := fun i => (l i).length
  have a := h.liftFin n
  exact Atom.Probe.mapTables (l := l) (n := fun i => (x i).F.markCount b)
    (fun i => ((x i).source.projection b).points)
    (Atom.Probe.count (l := l) (f := fun i => (x i).act) hl)
    ((visible_marks o).mark a.data a.top a.scale a.pointwise (fun j => (l j.1).get j.2)
      (Atom.Probe.entries (l := l) (f := fun i => (x i).act) hl h.data.degree))

end Measured

end GI.Quartic.OrdinaryRAM.Regular.Rows

