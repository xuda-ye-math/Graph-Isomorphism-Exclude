module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Select

@[expose] public section

/-!
# Filling all rows above a matching top element

The joint top determines one column in each row. The chosen
representative of that entry has the required old top. Therefore the
consistency test in the semantic fill operation always succeeds here.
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

variable (q : Query) (z : q.Top)

abbrev fill := q.child.problem.fill q.a.system q.a.base q.a.cells q.child.pair z

variable (valid : q.a.gate) (hz : q.topFits z)
include valid hz

theorem fill_top : q.outer (q.fill z) = z :=
  q.child.problem.fill_top q.a.system q.a.base q.a.cells valid.1 hz

theorem fill_letter (i : q.a.labels) :
    q.rowView (q.atLabel (q.fill z) i) = q.localView (q.transported i (q.picked z i)) := by
  have ok := fun j => (q.child.problem.projectPick_mem q.a.system q.a.cells valid.1 hz j).2
  unfold fill GI.Vector.Homogeneous.Relative.fill
  rw [dite_eq_left ok]
  rfl

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

variable (valid : ∀ a, (x a).a.gate)
    (z : ∀ a, (x a).Top) (hz : Scan.Table Γ (fun a => (z a).val))
    (fit : ∀ a, (x a).topFits (z a))

include valid hz fit

theorem picked (i : ∀ a, (x a).a.labels) (hi : Num Γ (fun a => label (x a).a (i a))) :
    Scan.Table Γ (fun a => (x a).carrier ((x a).picked (z a) (i a))) :=
  Word.congr (h.representative z hz i hi) (fun a =>
    congrArg (Codec.permutation (x a).n).put
      (congrArg (x a).carrier ((x a).pick_eq (z a) (i a) (valid a) (fit a)).symm))

theorem fill_letter (i : ∀ a, (x a).a.labels) (hi : Num Γ (fun a => label (x a).a (i a))) :
    Scan.Table Γ (fun a => (x a).rowView ((x a).atLabel ((x a).fill (z a)) (i a))) := by
  let g := fun a => (x a).picked (z a) (i a)
  have vis := h.transported i hi g (h.picked valid z hz fit i hi)
  exact Word.congr (h.localAt (fun a => (x a).transported (i a) (g a)) vis)
    (fun a => congrArg (Codec.permutation (x a).width).put
      ((x a).fill_letter (z a) (valid a) (fit a) (i a)).symm)

theorem fill : Scan.Table Γ (fun a => (x a).chart ((x a).fill (z a))) := by
  let n := fun a => (x a).count
  apply h.chart (fun a => (x a).fill (z a))
  · apply Word.congr hz
    exact fun a => congrArg (Codec.permutation (x a).dimension).put
      (congrArg Subtype.val ((x a).fill_top (z a) (valid a) (fit a)).symm)
  exact (h.liftFin n).fill_letter (fun t => valid t.1) (fun t => z t.1) (hz.liftFin n)
    (fun t => fit t.1) (fun t => (x t.1).position t.2) (position (x := x))

end Data

end GI.Quartic.Large.Linear.Jobs.Join
