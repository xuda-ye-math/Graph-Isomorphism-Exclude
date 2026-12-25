module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Directions
public import Isomorphism.LogSquared.PrincipalRAM.Difference
public import GIMachine.Quartic.Elimination.Frame

@[expose] public section

/-!
# Assembling all differences of a local subgroup

For each lifted generator we read a whole block of rows. Only the row
counts are discarded when the blocks are concatenated. The output is
the exact list of directions used in the support test.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Layer GI.Faithful.Ordinary.Elementary GI.RAM.First
open GI.RAM.Quartic

namespace Local

variable {d : ℕ} {j : Internal d} (B U : Slice j.base) [v : B.VectorLayer U]

def moved (g : j.cover.group) :=
  (B.chart U).gens.map fun x => (Slots.action B U).act g x - x

theorem size (l : List j.cover.group) :
    (l.flatMap (moved B U)).length = l.length * (B.chart U).gens.length :=
  Delta.length (Slots.action B U) (B.chart U) l

end Local

abbrev Source.directions (s : Source) (j : Fin s.x.F.m) :=
  (s.task.rows s.x.F s.active).xs j

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}

set_option maxHeartbeats 650000 in
theorem Fields.directions (h : Fields Γ u)
    (j : ∀ i, Fin (u i).x.F.m) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Elimination.rows (u i).M.coords.tests ((u i).directions (j i))) := by
  let l := fun i => (u i).x.F.coverGens (j i)
  let k := fun i => (l i).length
  let r := fun i => Local.moved (j := (u i).x.j) (v := (u i).q.vector)
    (u i).q.lower (u i).q.upper
  have hl : Num Γ k := (h.lifted j hj).count.congr fun _ => List.length_map _
  have hg := Atom.Probe.entries (l := l)
    (f := fun i => ⇑(u i).x.j.cover.group.subtype) (h.lifted j hj) h.size
  have hw := Local.difference (j := fun z : Σ i, Fin (k i) => (u z.1).x.j)
    (hd := fun z => (u z.1).x.hd)
    (B := fun z => (u z.1).q.lower) (U := fun z => (u z.1).q.upper)
    (v := fun z => (u z.1).q.vector) (h.chart.lift k)
    (fun z => (l z.1).get z.2) hg
  have hm := Elimination.count h.entry.basis
  apply Elimination.flatRows (cs := fun i => (u i).M.coords.tests) l
    r hl _ hw
  exact (hl.mul hm).congr fun i =>
    (Local.size (j := (u i).x.j) (v := (u i).q.vector)
      (u i).q.lower (u i).q.upper (l i)).symm

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal
