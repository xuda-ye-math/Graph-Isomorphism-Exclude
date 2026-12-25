module

public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Owner
public import Isomorphism.First.Alternative.Register.Initial

@[expose] public section

/-!
# Rebuilding the installed vector from a pointwise frame

Every slot starts with a pair for each kernel generator. The lifted
entry comes first. A final block pairs each relation with the identity.
Together these two blocks give the full ordered lookup list.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {d : α → ℕ} {j : ∀ i, Internal (d i)}
    {F : ∀ i, Frame (j i)}

theorem roots (hr : PermList Γ (fun i => (F i).generators.map (j i).cover.group.subtype)) :
    PermList Γ (fun i => (F i).roots.map fun g => g.val.val) :=
  Word.congr hr fun i => congrArg (Codec.permutation _).list.put (FrameTable.roots_eq (F i))

theorem relations (F : ∀ i, Frame (j i))
    (hs : PermList Γ (fun i => (j i).cover.relations.map (j i).cover.group.subtype)) :
    PermList Γ (fun i => (F i).rels.map fun g => g.val.val) :=
  Word.congr hs fun i => congrArg (Codec.permutation _).list.put (FrameTable.relations_eq (F i))

variable (hn : Num Γ (fun i => (j i).degree))
    (hk : Word Γ (fun i => FrameTable.Promotion.key (F i).owner))
    (hp : ∀ i, FrameTable.Pointwise (F i))

include hn hk hp

theorem liftTable (a : ∀ i, Fin (F i).m) (ha : Num Γ (fun i => (a i).val))
    (l : ∀ i, List (F i).kernel)
    (hl : PermList Γ (fun i => (l i).map fun g => g.val.val)) :
    Scan.Table (Γ.bindFin fun i => (l i).length)
      (fun z => ((F z.1).lift (a z.1) ((l z.1).get z.2)).val.val) := by
  let k := fun i => (l i).length
  have h := Atom.Probe.entries (l := l) (f := fun _ g => g.val.val) hl hn
  exact clip (Γ := Γ.bindFin k) (n := fun z => (j z.1).degree)
    (m := fun z => (F z.1).m) (o := fun z => (F z.1).owner)
    (hk.liftFin k) (fun z => a z.1)
    (fun z => hp z.1 (a z.1) ((l z.1).get z.2)) (hn.liftFin k) (ha.liftFin k) h

theorem liftedRows (a : ∀ i, Fin (F i).m) (ha : Num Γ (fun i => (a i).val))
    (l : ∀ i, List (F i).kernel)
    (hl : PermList Γ (fun i => (l i).map fun g => g.val.val)) :
    PermList Γ (fun i => (l i).map fun g => ((F i).lift (a i) g).val.val) :=
  Atom.Probe.mapTables (l := l) (fun i g => ((F i).lift (a i) g).val.val)
    (hl.count.congr fun _ => List.length_map _) (liftTable hn hk hp a ha l hl)

variable (hr : PermList Γ (fun i => (F i).generators.map (j i).cover.group.subtype))
    (hs : PermList Γ (fun i => (j i).cover.relations.map (j i).cover.group.subtype))

include hr hs

theorem lookup (a : ∀ i, Fin (F i).m) (ha : Num Γ (fun i => (a i).val)) :
    Scan.Batch Γ (fun i => FrameTable.lookupList (F i) (a i)) := by
  let r := fun i => (F i).roots
  let s := fun i => (F i).rels
  let c := fun i => (Tables.Packet.columnCodec (j i).degree (j i).degree).put
  have hr' := roots (F := F) hr
  have hs' := relations F hs
  have nr := Atom.Probe.count (l := r) (f := fun _ g => g.val.val) hr'
  have ns := Atom.Probe.count (l := s) (f := fun _ g => g.val.val) hs'
  have left := liftTable hn hk hp a ha r hr'
  have right := Atom.Probe.entries (l := r) (f := fun _ g => g.val.val) hr' hn
  have first := Restrict.flatMap_word (l := r)
    (f := fun i g => c i (((F i).lift (a i) g).val.val,g.val.val)) nr
    (Word.append left right)
  have rel := Atom.Probe.entries (l := s) (f := fun _ g => g.val.val) hs' hn
  have last := Restrict.flatMap_word (l := s)
    (f := fun i g => c i (g.val.val,1)) ns
    (Word.append rel (Scan.Table.identity (hn.liftFin fun i => (s i).length)))
  apply ((nr.add ns).put.append (first.append last)).congr
  intro i
  simp only [FrameTable.lookup_eq,Codec.list,List.length_append,List.length_map,
    List.flatMap_append,List.flatMap_map]
  rfl

theorem installed :
    Word Γ (fun i => FrameTable.installedVector (F i)) := by
  let m := fun i => (F i).m
  let f := fun i a => (Tables.Packet.columnCodec (j i).degree (j i).degree).list.put
    (FrameTable.lookupList (F i) a)
  have h := lookup (Γ := Γ.bindFin m) (d := fun z => d z.1)
    (j := fun z => j z.1) (F := fun z => F z.1)
    (hn.liftFin m) (hk.liftFin m) (fun z => hp z.1) (hr.liftFin m) (hs.liftFin m)
    Sigma.snd (Num.finIndex Γ m)
  have hm := slots hk
  apply (hm.put.append (Word.tabulateFin hm (f := f) h)).congr
  intro i
  rw [FrameTable.installedVector,FrameTable.vector_eq]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
