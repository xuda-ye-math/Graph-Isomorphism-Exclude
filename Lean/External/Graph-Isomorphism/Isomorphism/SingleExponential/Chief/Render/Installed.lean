module

public import Isomorphism.SingleExponential.Chief.Render.Generators
public import Isomorphism.SingleExponential.Chief.Rows.Perm
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# The installed labels and their stabilizer generators

The full list is read in the same row order as the mixed chart.
Applying the permutation computation to every given generator supplies
the paired action used for the stabilizer traversal.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

theorem Shown.labels (w : Shown Γ z) : Labels Γ z := by
  let : ∀ i, Nontrivial (z i).M.V := fun i => (z i).C.nontrivial
  let main := fun i => (z i).main
  let l := fun i => (z i).M.gens
  let b := fun i => (l i).length
  have hn := Atom.Probe.count (l := l) (f := fun i => (z i).u) w.data.perms
  have hg := Atom.Probe.entries (l := l) (f := fun i => (z i).u) w.data.perms w.data.degree
  have h := (w.layers.liftFin b).jointPermAt (w.degree.liftFin b)
    (w.scale.liftFin b) (fun t => main t.1) (fun t => (l t.1).get t.2) hg
  exact ⟨w.layers.jointCountAt w.degree w.scale main,
    Atom.Probe.mapTables (l := l) (fun i => ((z i).C.orderedChart (main i)).labels.toPerm) hn h⟩

theorem labels_visible : LabelsVisible := fun _ w => w.labels

theorem Shown.generators [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, (z i).Row) (hr : Num Γ (fun i => (r i).val)) :
    PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))) :=
  w.generatorsOfLabels r hr w.labels

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
