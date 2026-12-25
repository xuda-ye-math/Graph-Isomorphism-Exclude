module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic
public import Isomorphism.First.Quartic.First.Linear.Jobs.Vector
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows
public import GIReduce.Bound.Layers.Encoding
public import GIReduce.Bound.Ordinary.Elementary.Restore

@[expose] public section

/-!
# The interface of an ordinary elementary affine entry

The compacted pair is retained beside the packet. Even a reply without
an exactness proof must be shifted back on the same paired domain.
-/

namespace GI.Quartic.Large.Linear.Engine

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine (packet)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type}

structure EntryData (Γ : Context α) (x : α → Sample) {B U : ∀ i, (x i).Slice}
    [∀ i, (B i).VectorLayer (U i)]
    (e : ∀ i, Elementary.Entry (j := (x i).j) (hd := (x i).hd) (B i) (U i)) : Prop where
  request : Word Γ (fun i => packet (Jobs.cover (e i).frame) (e i).job)
  pair : Word Γ (fun i => (x i).t.pairBits (e i).pair)
  restore : ∀ r : ∀ i, (e i).frame.Clipped,
    Word Γ (fun i => Jobs.vectorReply (e i).frame (r i).data) →
    AtPairs Γ x (fun i => (e i).restore (r i))

def EntriesAt (phase : Phase) : Prop :=
  ∀ {α : Type} {Γ : Context α} {x : α → Sample} {B U : ∀ i, (x i).Slice}
    [∀ i, (B i).VectorLayer (U i)] {p : ∀ i, GeneratorCoset ((x i).t.Source × (x i).t.Source)},
    Given Γ x phase → At Γ x B → At Γ x U →
    ∀ above : ∀ i, (x i).j.cover.denominator ≤ (B i).group,
      AtPairs Γ x (fun i => ⟨some (p i),1⟩) →
      ∀ agree : ∀ i, (x i).t.agrees (U i) (p i),
        EntryData Γ x (B := B) (U := U)
          (fun i => Elementary.Entry.make (above i) (p i) (agree i))

abbrev Entries := EntriesAt .whole

end GI.Quartic.Large.Linear.Engine
