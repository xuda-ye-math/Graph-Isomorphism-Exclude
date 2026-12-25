module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Coordinates

@[expose] public section

/-!
# The simultaneous subgroup on the synchronized rows

The original cover element supplies the joint top. In each local
coordinate it acts between two independently computed alignments.
The whole list is mapped without changing the generator order.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

namespace Query

variable (q : Query)

abbrev transported (i : q.a.labels) (g : q.child.frame.G) :=
  (q.child.problem.transport q.a.system q.a.base i g).val

theorem transport_eq (i : q.a.labels) (g : q.child.frame.G) :
    q.carrier (q.transported i g) =
      q.carrier (q.align i) * q.carrier g * (q.carrier (q.align (q.orbit.act i g)))⁻¹ := by
  rw [← map_inv,← map_mul,← map_mul]
  rfl

abbrev simultaneous := q.chart.comp q.diagonal
abbrev simultaneousList := q.child.frame.gens.map q.simultaneous

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

omit h in
theorem position : Num (Γ.bindFin (fun a => (x a).count))
    (fun t => label (x t.1).a ((x t.1).position t.2)) :=
  (Num.finIndex Γ (fun a => (x a).count)).congr
    (fun t => ((x t.1).label_position t.2).symm)

theorem transported (i : ∀ a, (x a).a.labels) (hi : Num Γ (fun a => label (x a).a (i a)))
    (g : ∀ a, (x a).child.frame.G) (hg : Scan.Table Γ (fun a => (x a).carrier (g a))) :
    Scan.Table Γ (fun a => (x a).carrier ((x a).transported (i a) (g a))) := by
  have p := h.align i hi
  have q := h.align (fun a => (x a).orbit.act (i a) (g a)) (h.move g hg i hi)
  apply Word.congr ((p.mul hg h.parent.degree).mul (q.inv h.parent.degree) h.parent.degree)
  exact fun a => congrArg (Codec.permutation _).put ((x a).transport_eq (i a) (g a)).symm

theorem simultaneous (g : ∀ a, (x a).child.frame.G)
    (hg : Scan.Table Γ (fun a => (x a).carrier (g a))) :
    Scan.Table Γ (fun a => (x a).simultaneous (g a)) := by
  let n := fun a => (x a).count
  have d := h.liftFin n
  have u := d.transported (fun t => (x t.1).position t.2) (position (x := x))
    (fun t => g t.1) (hg.liftFin n)
  apply h.chart (fun a => (x a).diagonal (g a)) (h.jointAt g hg)
  exact d.localAt (fun t => (x t.1).transported ((x t.1).position t.2) (g t.1)) u

theorem simultaneousList : PermList Γ (fun a => (x a).simultaneousList) := by
  let l := fun a => (x a).child.frame.gens
  let k := fun a => (l a).length
  let f := fun a g => (x a).carrier g
  have n := Atom.Probe.count (l := l) (f := f) h.parent.columns.gens
  have gs := Atom.Probe.entries (l := l) (f := f) h.parent.columns.gens h.parent.degree
  exact Atom.Probe.mapTables (l := l) (fun a => (x a).simultaneous) n
    ((h.liftFin k).simultaneous (fun t => (l t.1).get t.2) gs)

end Data

end GI.Quartic.Large.Linear.Jobs.Join
