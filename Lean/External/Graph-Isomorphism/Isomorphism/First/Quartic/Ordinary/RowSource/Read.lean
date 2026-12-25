module

public import Isomorphism.First.Quartic.Ordinary.RowSource.Data
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Packet
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# Decoding the measured frame and the raw pair coset

The copy of the frame includes its original payload. It determines
the degree used to split the list of pairs from the two final tables.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}

structure Parsed (Γ : Formula.Context α) (x : α → Instance b) : Prop where
  given : Layers.Given Γ (fun i => (x i).layer)
  generators : Scan.Batch Γ (fun i =>
    (x i).w.generators.map (data (x i).v.cover.group.subtype))
  rep : Scan.Record Γ (fun i => data (x i).v.cover.group.subtype (x i).w.rep)

private theorem readRecord {n : α → ℕ} (hn : Num Γ n)
    (p : ∀ i, Perm (n i) × Perm (n i))
    (h : Word Γ (fun i => (Tables.Packet.columnCodec (n i) (n i)).put (p i))) :
    Scan.Record Γ p := by
  have r : Word Γ (fun i => (Codec.permutation (n i)).put (p i).2) :=
    (h.afterFields (hn.add (Num.const Γ 1))).congr fun _ => Restrict.after_perm _ _ 0
  exact ⟨(Restrict.before_word h r).congr fun _ => Restrict.before_append _ _,r⟩

theorem parse (hd : Num Γ (fun i => (x i).d)) (h : Word Γ (fun i => (x i).wire)) :
    Parsed Γ x := by
  obtain ⟨hs,hw⟩ := Fields.split (w := fun i => (x i).layer.source)
    (tail := fun i => (x i).layer.pair (x i).w) h
  obtain ⟨hm,hf⟩ := Labels.readNat (n := fun i => (x i).measure)
    (x := fun i => packet (x i).F) hs
  have g : Layers.Given Γ (fun i => (x i).layer) := ⟨hd,hm,hf⟩
  have hn : Num Γ (fun i => (x i).v.degree) := g.size
  let l := fun i => (x i).w.generators.map (data (x i).v.cover.group.subtype)
  let p := fun i => data (x i).v.cover.group.subtype (x i).w.rep
  obtain ⟨hl,hr⟩ := Layers.Pair.splitBatch hn l
    (fun i => (Tables.Packet.columnCodec (x i).v.degree (x i).v.degree).put (p i)) hw
  exact ⟨g,hl,readRecord hn p hr⟩

end GI.Quartic.OrdinaryRAM.Regular.Rows
