module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Callback.Dispatch

@[expose] public section

/-!
# Writing the installed vector of an erased frame

Erasing trivial factors leaves the kernel of the top action in the
cover. The sole slot has constant lift one, even for a generator
that acts nontrivially on the cover. We therefore write that lift
directly without a pointwise hypothesis on the erased frame.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Abelian.Preliminary GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine

namespace Blank

open GI.Quartic.OrdinaryRAM.Regular.Layers.Visible

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {j : ∀ i, Internal (d i)}
    {F : ∀ i, Frame (j i)}

variable (hn : Num Γ (fun i => (j i).degree))
    (zero : ∀ i a x, (F i).lift a x = 1)
    (hr : PermList Γ (fun i => (F i).generators.map (j i).cover.group.subtype))
    (hs : PermList Γ (fun i => (j i).cover.relations.map (j i).cover.group.subtype))

include hn zero hr hs

theorem lookup (a : ∀ i, Fin (F i).m) :
    Scan.Batch Γ (fun i => FrameTable.lookupList (F i) (a i)) := by
  let r := fun i => (F i).roots
  let s := fun i => (F i).rels
  let c := fun i => (Tables.Packet.columnCodec (j i).degree (j i).degree).put
  have hr' := roots (F := F) hr
  have hs' := relations F hs
  have nr := Atom.Probe.count (l := r) (f := fun _ g => g.val.val) hr'
  have ns := Atom.Probe.count (l := s) (f := fun _ g => g.val.val) hs'
  have left := Scan.Table.identity (hn.liftFin fun i => (r i).length)
  have right := Atom.Probe.entries (l := r) (f := fun _ g => g.val.val) hr' hn
  have first := Restrict.flatMap_word (l := r)
    (f := fun i g => c i (1,g.val.val)) nr (Word.append left right)
  have rel := Atom.Probe.entries (l := s) (f := fun _ g => g.val.val) hs' hn
  have last := Restrict.flatMap_word (l := s)
    (f := fun i g => c i (g.val.val,1)) ns
    (Word.append rel (Scan.Table.identity (hn.liftFin fun i => (s i).length)))
  apply ((nr.add ns).put.append (first.append last)).congr
  intro i
  simp only [FrameTable.lookup_eq,Codec.list,List.length_append,List.length_map,
    List.flatMap_append,List.flatMap_map,zero]
  rfl

theorem installed (hk : Word Γ (fun i => FrameTable.Promotion.key (F i).owner)) :
    Word Γ (fun i => FrameTable.installedVector (F i)) := by
  let m := fun i => (F i).m
  let f := fun i a => (Tables.Packet.columnCodec (j i).degree (j i).degree).list.put
    (FrameTable.lookupList (F i) a)
  have h := lookup (Γ := Γ.bindFin m) (d := fun z => d z.1)
    (j := fun z => j z.1) (F := fun z => F z.1)
    (hn.liftFin m) (fun z => zero z.1) (hr.liftFin m) (hs.liftFin m) Sigma.snd
  have hm := slots hk
  apply (hm.put.append (Word.tabulateFin hm (f := f) h)).congr
  intro i
  rw [FrameTable.installedVector,FrameTable.vector_eq]
  rfl

theorem frame (hk : Word Γ (fun i => FrameTable.Promotion.key (F i).owner))
    (hg : PermList Γ (fun i => (j i).cover.generators.map (j i).cover.group.subtype))
    (hl : Word Γ (fun i => coset (j i).cover.group.subtype (j i).left))
    (hu : Word Γ (fun i => coset (j i).cover.group.subtype (j i).right)) :
    Word Γ (fun i => packet (F i)) := by
  have v := installed (F := F) hn zero hr hs hk
  have hw : Word Γ (fun i => (j i).payload.encode) :=
    hn.put.append (Word.append hg (Word.append hs (hl.append hu)))
  exact (GI.RAM.Quartic.Aligned.Common.Fields.frame_word hk).append
    ((GI.RAM.Quartic.Aligned.Common.Fields.frame_word v).append hw)

end Blank

end GI.Quartic.Large.Linear.Jobs.AttachRAM
