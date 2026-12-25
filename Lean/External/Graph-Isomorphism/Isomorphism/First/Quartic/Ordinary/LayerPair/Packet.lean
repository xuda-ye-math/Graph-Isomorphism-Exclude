module

public import Isomorphism.First.Quartic.Ordinary.Layers.Data
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Columns
public import Isomorphism.First.Quartic.First.Linear.Engine.Payload
public import Isomorphism.First.Quartic.First.Linear.Visible
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Components of the ordinary frame packet

The two leading fields carry the partition key and the installed
table. A nonempty set of slots lets the machine recover the original
kernel generators, including repeated generators, from the first row.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

noncomputable section

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}

namespace Given

variable (hx : Given Γ x)

include hx

theorem parts : Word Γ (fun i => FrameTable.Promotion.key (x i).F.owner) ∧
    Word Γ (fun i => FrameTable.installedVector (x i).F) ∧
    Word Γ (fun i => (x i).j.payload.encode) := by
  obtain ⟨k,r⟩ := GI.RAM.Quartic.Aligned.Common.Fields.split
    (w := fun i => FrameTable.Promotion.key (x i).F.owner)
    (tail := fun i => Driver.frame (FrameTable.installedVector (x i).F) ++
      (x i).j.payload.encode) hx.frame
  exact ⟨k,GI.RAM.Quartic.Aligned.Common.Fields.split r⟩

theorem payload : Word Γ (fun i => (x i).j.payload.encode) := hx.parts.2.2

private theorem parsed : Large.Linear.Engine.Input Γ
    (fun i => ⟨(x i).d,(x i).hd,(x i).j⟩) :=
  Large.Linear.Engine.parse hx.payload

theorem size : Num Γ (fun i => (x i).j.degree) := hx.parsed.n

theorem generators : PermList Γ (fun i =>
    (x i).j.cover.generators.map (x i).j.cover.group.subtype) :=
  hx.parsed.generators

theorem relations : PermList Γ (fun i =>
    (x i).j.cover.relations.map (x i).j.cover.group.subtype) :=
  hx.parsed.relations

theorem left : Word Γ (fun i => (GI.Faithful.Payload.cosetCodec (x i).j.degree).put
    ((x i).j.left.project (x i).j.cover.group.subtype)) :=
  hx.parsed.left

theorem right : Word Γ (fun i => (GI.Faithful.Payload.cosetCodec (x i).j.degree).put
    ((x i).j.right.project (x i).j.cover.group.subtype)) :=
  hx.parsed.right

theorem kernel (hm : ∀ i, 0 < (x i).F.m) : PermList Γ (fun i =>
    (x i).F.generators.map (x i).j.cover.group.subtype) := by
  have row := Pair.firstBatch hx.size hm (fun i => FrameTable.lookupList (x i).F) hx.parts.2.1
  have hr : Num Γ (fun i => (x i).j.cover.relations.length) :=
    hx.relations.count.congr fun _ => List.length_map _
  apply Word.congr (Pair.prefixSecond hx.size row (row.count.sub hr) (fun _ => Nat.sub_le ..))
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Large.Linear.column_eq (x i).F ⟨0,hm i⟩)

end Given

end

end GI.Quartic.OrdinaryRAM.Regular.Layers
