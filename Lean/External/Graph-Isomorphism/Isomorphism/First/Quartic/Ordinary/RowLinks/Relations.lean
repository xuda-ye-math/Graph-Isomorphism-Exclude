module

public import Isomorphism.First.Quartic.Ordinary.RowLinks.Select

@[expose] public section

/-!
# Writing the late relations in their prescribed order

For each row the side acts on the original cover. Transfer its chosen
list to the marks, clip each permutation to that row and concatenate
in row order. Finally sift in the enlarged degree. This also fixes the
compression order needed for replies to the restoration call.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height GI.Height.Alignment

variable {α : Type} {Γ : Formula.Context α}

namespace Panel.Known

theorem embedded {p : α → Panel} [∀ i, DecidableEq (p i).G] (h : Known Γ p)
    (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val))
    (l : ∀ i, List (p i).x.P.top.ker)
    (hl : Shown Γ (fun i => (p i).onKernel) l) :
    PermList Γ (fun i => ((l i).map ((p i).x.P.embedAt (a i))).map
      (p i).x.permutation) := by
  let n := fun i => (l i).length
  let f := fun i => ⇑((p i).points.comp (p i).x.P.top.ker.subtype)
  have hv := h.mark_list l hl
  have hn := Atom.Probe.count (l := l) (f := f) hv
  have hg := Atom.Probe.entries (l := l) (f := f) hv h.marks
  have he := (h.liftFin n).embed (fun j => a j.1) (ha.liftFin n)
    (fun j => (l j.1).get j.2) hg
  apply Word.congr (Atom.Probe.mapTables (l := l) (n := fun i => (p i).s + (p i).n)
    (fun i g => (p i).x.permutation ((p i).x.P.embedAt (a i) g)) hn he)
  intro i
  simp only [List.map_map,Function.comp_def]

end Panel.Known

namespace LateSide

variable (r : LateSide)

theorem all_eq : (r.x.source.allRelations r.A).map r.p.x.permutation =
    (List.finRange r.p.k).flatMap fun a =>
      ((r.chosen a).map (r.p.x.P.embedAt a)).map r.p.x.permutation := by
  change (Copies.relations r.p.x.P (List.finRange r.p.k) r.chosen).map r.p.x.permutation = _
  rw [Copies.relations,List.map_flatMap]

theorem reduce_eq : (r.x.source.lateRelations r.A).map r.p.x.permutation =
    compressGenerators ((r.x.source.allRelations r.A).map r.p.x.permutation) :=
  Atom.Grow.reduce_map (r.x.source.lateDomain r.A) r.p.x.permutation
    r.p.x.permutation_injective _

namespace Given

variable {r : α → LateSide} (h : Given Γ r) (o : Operations)
include h o

theorem all : PermList Γ (fun i => ((r i).x.source.allRelations (r i).A).map
    (r i).p.x.permutation) := by
  let n := fun i => (List.finRange (r i).p.k).length
  have g := h.liftFin n
  have hx := Panel.index_value (Γ := Γ) (fun i => (r i).p.k)
  have hl := g.chosen o (fun z => Panel.atIndex z.2) hx
  have he := g.panel.embedded (fun z => Panel.atIndex z.2) hx
    (fun z => (r z.1).chosen (Panel.atIndex z.2)) hl
  exact Word.congr (Panel.collect (fun i a => (((r i).chosen a).map
    ((r i).p.x.P.embedAt a)).map (r i).p.x.permutation) h.panel.rows he)
    fun i => congrArg (Codec.permutation _).list.put (r i).all_eq.symm

theorem relations : PermList Γ (fun i => ((r i).x.source.lateRelations (r i).A).map
    (r i).p.x.permutation) :=
  Word.congr ((h.all o).compressed (h.panel.topDegree.add h.panel.marks)) fun i =>
    congrArg (Codec.permutation _).list.put (r i).reduce_eq.symm

end Given
end LateSide
end GI.Quartic.OrdinaryRAM.Regular.Rows

