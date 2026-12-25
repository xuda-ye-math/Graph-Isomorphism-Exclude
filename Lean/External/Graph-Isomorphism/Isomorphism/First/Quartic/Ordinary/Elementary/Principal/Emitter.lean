module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Members

@[expose] public section

/-!
# Two encodings of synchronized lists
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

theorem Batch.double {X Y Z : Type} (xs : List X) (f : X → Y) (g : Y → Z)
    (c : Codec Z) (emit : X → Bits) (h : ∀ x, emit x = c.put (g (f x))) :
    Batch.encode xs emit = c.list.put ((xs.map f).map g) := by
  change _ = Codec.nat.put ((xs.map f).map g).length ++
      ((xs.map f).map g).flatMap c.put
  rw [Batch.encode,List.length_map,List.length_map,List.flatMap_map,List.flatMap_map]
  exact congrArg (Codec.nat.put xs.length ++ ·)
    (congrArg (fun u => xs.flatMap u) (funext h))

namespace Source

variable (s : Source) (z : s.Sync)

def record := (Codec.permutation s.width).put (s.chart.map z) ++
  ((Codec.permutation s.x.F.degree).put (s.outer z).val ++
   (Codec.permutation s.roster.length).put (s.permLabels z))

def image := (Codec.permutation s.width).put (s.chart.map z)

def rowCodec := (Codec.permutation s.width).pair
  ((Codec.permutation s.x.F.degree).pair Codec.nat.list)

def fullRow (b : s.Probe) :=
  Jobs.chartRow (s.direct b) (s.layout b) (s.task.top s.x.F).range.subtype

set_option maxHeartbeats 800000 in
theorem record_eq (b : s.Probe) :
    s.record z = s.rowCodec.put (s.fullRow b (s.encode z)) := by
  have h₁ : (s.direct b).view.ρ.toPerm = s.Cover.subtype :=
    s.task.principal_view s.x.F s.q.inside s.active s.x.exact b
  have h₂ : (s.direct b).top (s.encode z) = s.outer z :=
    s.task.principal_read s.x.F s.q.inside s.active s.x.exact b z
  unfold record rowCodec fullRow Jobs.chartRow
  rw [h₁,h₂,s.row_slots b z]
  rfl

theorem record_list (xs : List s.Sync) (b : s.Probe) :
    Batch.encode xs s.record = s.rowCodec.list.put ((xs.map s.encode).map (s.fullRow b)) := by
  exact Batch.double xs s.encode (s.fullRow b) s.rowCodec s.record (fun w => s.record_eq w b)

theorem image_list (xs : List s.Sync) (b : s.Probe) :
    Batch.encode xs s.image = (Codec.permutation s.width).list.put
      ((xs.map s.encode).map (s.direct b).view.ρ.toPerm) := by
  have h₁ : (s.direct b).view.ρ.toPerm = s.Cover.subtype :=
    s.task.principal_view s.x.F s.q.inside s.active s.x.exact b
  rw [h₁]
  exact Batch.double xs s.encode s.Cover.subtype (Codec.permutation s.width) s.image
    (fun _ => rfl)

end Source

def Printable (f : ∀ s : Source, s.Sync → Bits) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {z : ∀ i, (u i).Sync}, Signal Γ u z → Word Γ (fun i => f (u i) (z i))

theorem printRecord : Printable Source.record := by
  intro α Γ u z h
  exact Word.append h.permutation (Word.append h.outer h.labels)

theorem printImage : Printable Source.image := by
  intro α Γ u z h
  exact h.permutation

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
