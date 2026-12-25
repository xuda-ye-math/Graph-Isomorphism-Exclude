module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Moving
public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Installed

@[expose] public section

/-!
# From an observable route to its independent action

The source and letter observations suffice to reproduce both
ordered columns of the exact prime-field system. The general
intertwiner solver then supplies a nonzero matrix in the original
coordinates. The two output forms expose its coefficient row and
its images on the ordered spanning list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Independent

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

namespace Shown

variable (h : Shown Γ z) (w : ∀ i, Route (z i).C.activePerm) (route : RouteData Γ z w)
include h route

theorem independentPairs :
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      (((z i).C.independentPairs (w i)).map Prod.fst)) ∧
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      (((z i).C.independentPairs (w i)).map Prod.snd)) := by
  obtain ⟨src,img⟩ := h.movingRows (w := w) route
  have fixed := h.fixedRows
  exact ⟨(Elimination.append_rows fixed src).congr fun i =>
      congrArg (Elimination.rows (z i).M.coords.endomorphisms.tests) ((z i).input_eq (w i)).symm,
    (Elimination.append_rows fixed img).congr fun i =>
      congrArg (Elimination.rows (z i).M.coords.endomorphisms.tests) ((z i).output_eq (w i)).symm⟩

theorem independentMatrix : Word Γ (fun i =>
    Elimination.row (z i).M.coords.endomorphisms.tests ((z i).C.independentMatrix (w i))) := by
  obtain ⟨left,right⟩ := h.independentPairs w route
  exact h.data.independent (fun i => (z i).C) w left right

theorem independentImages : Word Γ (fun i => Elimination.rows (z i).M.coords.tests
    ((z i).M.coords.gens.map ((z i).C.independentMatrix (w i)))) :=
  h.data.endImages _ (h.independentMatrix w route)

end Shown

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
