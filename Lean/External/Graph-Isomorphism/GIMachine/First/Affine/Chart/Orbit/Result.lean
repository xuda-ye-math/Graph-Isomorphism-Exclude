module

public import GIMachine.First.Affine.Chart.Orbit.Index
public import GIMachine.First.Affine.Chart.Orbit.Representatives
public import GIMachine.First.Affine.Chart.Seed.Transport

@[expose] public section

/-!
# Ordered factor representatives in an affine chart

The upper action is the composite of the two subgroup inclusions.
Thus the ambient list and the seed packet give all inputs for both
the orbit and the lookup of a supplied ambient element.
-/

namespace GI.RAM.First.Affine.Chart.Orbit

open Formula

variable {α : Type} {Γ : Context α} (z : α → Job) (h : Seeded Γ z)

include h

theorem reps :
    Image.Visible Γ (fun i => (z i).x) (fun i => (z i).w.reps) :=
  sectionReps (fun i => (z i).step.context) (fun i => (z i).w)
    h.data.size h.marker (Seed.givenRoot z h) h.data.ambient

theorem index (hr : Image.Visible Γ (fun i => (z i).x) (fun i => (z i).w.reps))
    (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Num Γ (fun i => ((z i).index (g i)).val) :=
  sectionIndex (fun i => (z i).step.context) (fun i => (z i).w)
    h.data.size h.marker (Seed.givenRoot z h) hr g hg
    (fun i => (z i).index (g i)) (fun i => (z i).index_eq (g i))

end GI.RAM.First.Affine.Chart.Orbit
