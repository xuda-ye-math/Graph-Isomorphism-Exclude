module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Signal
public import Isomorphism.First.Quartic.First.Linear.Jobs.Chart

@[expose] public section

/-!
# Slot permutations in the stored order
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Numbering

theorem perm_map {T : Type} (l : List T) (p : Perm l.length) (f : T → ℕ)
    (h : ∀ i, (p i).val + 1 = f (l.get i)) :
    (Codec.permutation l.length).put p = Codec.nat.list.put (l.map f) := by
  have he : l.map f = (List.ofFn (⇑p)).map (fun j => j.val+1) := by
    rw [List.map_ofFn,← List.ofFn_getElem_eq_map]
    exact congrArg List.ofFn (funext fun i => (h i).symm)
  rw [he]
  change Codec.nat.put (List.ofFn (⇑p)).length ++
      (List.ofFn (⇑p)).flatMap (Codec.label _).put =
    Codec.nat.put ((List.ofFn (⇑p)).map (fun j => j.val+1)).length ++
      ((List.ofFn (⇑p)).map (fun j => j.val+1)).flatMap Codec.nat.put
  rw [List.length_map,List.flatMap_map]
  rfl

end Numbering

namespace Source

variable (s : Source)

abbrev Probe := GI.Tables.Answer (s.task.Γ s.x.F)
abbrev direct (b : s.Probe) := s.task.principalDirect s.x.F s.q.inside s.active s.x.exact b
abbrev layout (b : s.Probe) := s.task.principalLayout s.x.F s.q.inside s.active s.x.exact b
abbrev encode := s.chart.map.rangeRestrict

def permLabels := s.number.permCongrHom.toMonoidHom.comp (s.letter.toPerm.comp s.outer)

theorem labels_moved (z : s.Sync) (j : s.Index) :
    s.permLabels z⁻¹ j = s.number
      (s.labels.act (s.roster.get j) (s.row z (s.roster.get j))) := by
  change s.number (s.letter.toPerm (s.outer z⁻¹) (s.roster.get j)) = _
  rw [RightAction.toPerm_apply,map_inv,inv_inv,s.row_letter]

theorem slot_number (b : s.Probe) (x : s.Label) :
    Jobs.slot (s.direct b) (some x) = (s.number x).val + 1 := rfl

theorem slot_apply (b : s.Probe) (z : s.Sync) (x : s.Label) :
    (s.layout b).slots (s.encode z) (some x) = some (s.letter.toPerm (s.outer z) x) := by
  change withEmpty (s.letter.toPerm ((s.direct b).top (s.encode z))) (some x) = _
  rw [withEmpty_some]
  have he : (s.direct b).top (s.encode z) = s.outer z :=
    s.task.principal_read s.x.F s.q.inside s.active s.x.exact b z
  rw [he]

theorem row_slots (b : s.Probe) (z : s.Sync) :
    (Codec.permutation s.roster.length).put (s.permLabels z) =
    Codec.nat.list.put ((s.direct b).rows.map fun x =>
      Jobs.slot (s.direct b) ((s.layout b).slots (s.encode z) (some x))) := by
  apply Numbering.perm_map s.roster
  intro j
  rw [slot_apply,slot_number]
  rfl

theorem slot_header (b : s.Probe) :
    (Codec.permutation s.roster.length).put 1 =
    Codec.nat.list.put ((s.direct b).rows.map fun x => Jobs.slot (s.direct b) (some x)) := by
  apply Numbering.perm_map s.roster
  intro j
  rw [slot_number,s.number_get]
  rfl

end Source

namespace Signal

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {z : ∀ i, (u i).Sync} (h : Signal Γ u z)

include h

theorem inverseLabels : Scan.Table Γ (fun i => (u i).permLabels (z i)⁻¹) := by
  let k := fun i => (u i).roster.length
  let g := fun w : Σ i, Fin (k i) =>
    (u w.1).row (z w.1) ((u w.1).roster.get w.2)
  have h0 := h.liftFin k
  have h1 := Num.finIndex Γ k
  have hg := h0.rowAt Sigma.snd h1
  have he := h0.fields.movedIndex Sigma.snd h1 g hg
  apply Scan.table (p := fun i => (u i).permLabels (z i)⁻¹) (k := k) h.fields.count
  exact he.congr fun w => congrArg Fin.val ((u w.1).labels_moved (z w.1) w.2).symm

theorem labels : Scan.Table Γ (fun i => (u i).permLabels (z i)) := by
  apply Word.congr (h.inverseLabels.inv h.fields.count)
  intro i
  simp only [map_inv,inv_inv]

end Signal

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
