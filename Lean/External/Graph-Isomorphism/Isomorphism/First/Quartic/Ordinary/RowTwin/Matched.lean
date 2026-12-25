module

public import Isomorphism.First.Quartic.Ordinary.RowTwin.Project
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Labels
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Pieces
public import Isomorphism.First.Alternative.Short.Pullback.Pick
public import GIReduce.Bound.Ordinary.Enlarge.Pair

@[expose] public section

/-!
# Lifting the first expansion's top into the second expansion

For each expanded generator on the first side, read its image in the
shared quotient. Reproduce the particular sift specified by the second
input, then apply the second expansion's diagonal lift. The order and
multiplicity of the first list are preserved throughout.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}

namespace Known

theorem pick (h : Known Γ p) (qs : ∀ i, List (p i).Q)
    (hq : PermList Γ (fun i => (qs i).map (p i).v)) :
    PermList Γ (fun i => ((qs i).map (p i).x.input.pick).map (p i).u) := by
  have ht := Pullback.pickList (fun i => (p i).u) (fun i => (p i).v)
    (fun i => (p i).x.faithful) (fun i => (p i).x.numbered.injective)
    (fun i => (p i).x.P.top) (fun i => (p i).x.generators)
    h.degree h.topDegree h.cover h.top qs hq
  apply Word.congr ht
  intro i
  dsimp only
  rw [List.map_map]
  rfl

variable (A B : ∀ i, (p i).x.Side)
    (hA : Known Γ (fun i => (p i).side (A i)))
    (hB : Known Γ (fun i => (p i).side (B i)))
include hA

theorem completeTop :
    PermList Γ (fun i => ((A i).E.complete.map (A i).read).map (p i).v) := by
  have ht := (project (fun i => (p i).v.comp (A i).read)
    (fun i => (A i).point) (fun i => (A i).E.complete)
    hA.topDegree hA.marks hA.grouped.complete).1
  apply Word.congr ht
  intro i
  dsimp only
  rw [List.map_map]
  rfl

include hB

theorem matched :
    PermList Γ (fun i => (A i).E.complete.map fun g =>
      (B i).E.permutation ((B i).pick ((A i).read g))) := by
  let qs := fun i => (A i).E.complete.map (A i).read
  have hp := hB.pick qs (completeTop A hA)
  have hl := hB.grouped.lift_list
    (fun i => (qs i).map (B i).presented.input.pick) hp
  apply Word.congr hl
  intro i
  simp only [qs,List.map_map,Function.comp_def,Presented.Side.pick]

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

