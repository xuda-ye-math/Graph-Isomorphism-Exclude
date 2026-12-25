module

public import Isomorphism.First.Quartic.Ordinary.RowTrial.Panels
public import Isomorphism.First.Quartic.Ordinary.RowTwin.Measured
public import GIReduce.Bound.Height.AlignedTables.Initial

@[expose] public section

/-!
# Initial panels on all original rows

Unlike the preliminary comparison, this comparison expands every
original row independently. The complete list of each enlarged side
is therefore formed before any grouping of row kernels.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}

namespace Known

theorem expanded (h : Known Γ p) :
    Column Γ (fun i => (p i).x.enlargement)
        (fun i => (p i).v.comp (p i).x.P.read) ∧
      Column Γ (fun i => (p i).x.enlargement) (fun i => (p i).x.P.value) := by
  have proj := project (fun i => (p i).v.comp (p i).x.P.read)
    (fun i => (p i).x.P.value) (fun i => (p i).x.complete)
    h.topDegree h.marks h.complete
  have size := h.topDegree.add h.marks
  exact ⟨⟨size,h.topDegree,h.complete,proj.1⟩,⟨size,h.marks,h.complete,proj.2⟩⟩

variable (A B : ∀ i, (p i).x.Side)
    (hA : Known Γ (fun i => (p i).side (A i)))
    (hB : Known Γ (fun i => (p i).side (B i)))
include hA hB

theorem panels (h : Known Γ p) :
    Panels Γ (fun i => (A i).initialPanel) (fun i => (B i).initialPanel)
      (fun i => (A i).presented.enlargement) (fun i => (B i).presented.enlargement)
      (fun i => (p i).x.numbered) := by
  refine ⟨h.parameter,hA.expanded.1,hB.expanded.1,hA.expanded.2,hB.expanded.2,
    ⟨h.topDegree,h.rows,h.numbered,h.numberedRows⟩,?_⟩
  apply h.cells.congr
  intro i
  simp only [Presented.window,Bool.and_true]
  rfl

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

