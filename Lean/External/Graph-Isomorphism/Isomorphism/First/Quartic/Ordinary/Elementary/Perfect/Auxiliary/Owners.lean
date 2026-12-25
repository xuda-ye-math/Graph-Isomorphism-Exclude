module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Labels

@[expose] public section

/-!
# Routing the chart positions and the slot permutations

The submitted chart uses every orbit in its natural order. Slot
zero denotes the unlabelled top domain and positive slots use the
same one-based convention as permutation entries.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary

namespace Source

variable (u : Source)

abbrev direct : Cover.Chart u.Cover u.Top u.Orbit u.dim :=
  u.task.orbitPresentation u.s.x.F u.w

abbrev layout : u.direct.Layout := u.task.orbitLayout u.s.x.F u.w

def owner (j : Fin u.dim) := Jobs.slot u.direct (u.layout.owner j)

theorem displayed : u.direct.view.ρ.toPerm = u.Cover.subtype :=
  u.task.orbit_view u.s.x.F u.w

theorem slot (j : u.Orbit) : Jobs.slot u.direct (some j) = j.val+1 :=
  congrArg (fun n : ℕ => n+1) (List.idxOf_finRange j)

theorem owner_left (j : Fin u.s.x.F.degree) : u.owner (Fin.castAdd u.tailWidth j) = 0 := by
  change Jobs.slot u.direct (Wreath.chartOwner u.s.x.F.degree u.L.count u.blockWidth
    (Fin.castAdd u.tailWidth j)) = 0
  rw [Wreath.chartOwner,finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem owner_right (j : Fin u.tailWidth) :
    u.owner (Fin.natAdd u.s.x.F.degree j) =
      (Wreath.rowOwner u.L.count u.blockWidth j).val+1 := by
  change Jobs.slot u.direct (Wreath.chartOwner u.s.x.F.degree u.L.count u.blockWidth
    (Fin.natAdd u.s.x.F.degree j)) = _
  rw [Wreath.chartOwner,finSumFinEquiv_symm_apply_natAdd]
  exact u.slot _

theorem slot_header :
    (Codec.permutation u.L.count).put 1 =
    Codec.nat.list.put (u.direct.rows.map fun i => Jobs.slot u.direct (some i)) :=
  Labels.slot_map 1 (fun i => Jobs.slot u.direct (some i)) (fun j => (u.slot j).symm)

theorem slot_record (g : u.Cover) :
    (Codec.permutation u.L.count).put (u.topAction (u.theta g)) =
    Codec.nat.list.put (u.direct.rows.map fun i => Jobs.slot u.direct (u.layout.slots g (some i))) :=
  Labels.slot_map (u.topAction (u.theta g))
    (fun i => Jobs.slot u.direct (u.layout.slots g (some i)))
    (fun j => (u.slot (u.topAction (u.theta g) j)).symm)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem headerSlots :
    Word Γ (fun i => Codec.nat.list.put ((u i).direct.rows.map fun a =>
      Jobs.slot (u i).direct (some a))) :=
  Word.congr (Scan.Table.identity h.count) fun i => (u i).slot_header

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

theorem owners :
    Word Γ (fun i => Codec.nat.list.put (List.ofFn (u i).owner)) :=
  Principal.Numbering.prefixed (fun i => Wreath.rowOwner (u i).L.count (u i).blockWidth)
    (fun i => (u i).owner) h.basic.degree (Labels.owner_indices h.count (h.blockWidth hw))
    (fun i => (u i).owner_left) (fun i => (u i).owner_right)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
