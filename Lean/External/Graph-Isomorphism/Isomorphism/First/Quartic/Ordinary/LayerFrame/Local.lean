module

public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Register
public import GIReduce.Bound.Height.Frame
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# Local kernels and assembly on an ordinary frame

Subtracting each projected generator from the original gives the
kernel of the local projection together with the denominator. In the
reverse direction the lifted local lists are concatenated in slot
order before the common relations are appended and the list reduced.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {d : α → ℕ} {j : ∀ i, Internal (d i)}
    {F : ∀ i, Frame (j i)} (hn : Num Γ (fun i => (j i).degree))
    (hk : Word Γ (fun i => FrameTable.Promotion.key (F i).owner))
    (hp : ∀ i, FrameTable.Pointwise (F i))
    (hr : PermList Γ (fun i => (F i).generators.map (j i).cover.group.subtype))
    (hs : PermList Γ (fun i => (j i).cover.relations.map (j i).cover.group.subtype))

include hn in
theorem reduceKernel (F : ∀ i, Frame (j i)) (l : ∀ i, List (F i).kernel)
    (hl : PermList Γ (fun i => (l i).map fun g => g.val.val)) :
    PermList Γ (fun i => ((F i).heightDomain.reduce (l i)).map fun g => g.val.val) := by
  apply Word.congr (hl.compressed hn)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (F i).heightDomain ((j i).cover.group.subtype.comp
      (F i).kernel.subtype) ((j i).cover.group.subtype_injective.comp
        (F i).kernel.subtype_injective) (l i)).symm

include hn hk hp hs

include hr in
theorem localKernel (a : ∀ i, Fin (F i).m) (ha : Num Γ (fun i => (a i).val)) :
    PermList Γ (fun i => ((F i).localKernel (a i)).map fun g => g.val.val) := by
  let r := fun i => (F i).roots
  let k := fun i => (r i).length
  have hr' := roots (F := F) hr
  have u := Atom.Probe.entries (l := r) (f := fun _ g => g.val.val) hr' hn
  have v := liftTable hn hk hp a ha r hr'
  have w := u.mul (v.inv (hn.liftFin k)) (hn.liftFin k)
  have rem := Atom.Probe.mapTables (l := r)
    (fun i g => ((F i).remainder (a i) g).val.val)
    (hr'.count.congr fun _ => List.length_map _) w
  apply reduceKernel hn F (fun i => ((F i).roots.map ((F i).remainder (a i))) ++ (F i).rels)
  apply Word.congr (rem.append (relations F hs))
  intro i
  simp only [List.map_append,List.map_map]
  rfl

set_option maxHeartbeats 600000 in
theorem assemble (S : ∀ i, Fin (F i).m → List (F i).kernel)
    (hS : PermList (Γ.bindFin fun i => (F i).m)
      (fun z => (S z.1 z.2).map fun g => g.val.val)) :
    PermList Γ (fun i => ((F i).ambientList (S i)).map (j i).cover.group.subtype) := by
  let l := fun i => List.finRange (F i).m
  let k := fun i => (l i).length
  have hm := slots hk
  have hl : Num Γ k := hm.congr fun _ => List.length_finRange.symm
  let a := fun z : Σ i, Fin (k i) => (l z.1).get z.2
  have ha : Num (Γ.bindFin k) (fun z => (a z).val) :=
    (Num.finIndex Γ k).congr fun z => by
      simp only [a,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have hs' : PermList (Γ.bindFin k) (fun z => (S z.1 (a z)).map fun g => g.val.val) :=
    Word.pull (Δ := Γ.bindFin k) hS (fun z => ⟨z.1,a z⟩) id (by
      intro u z
      cases u with
      | none =>
        change ones (z.2.val + 1) = ones ((a z).val + 1)
        simp only [a,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
      | some => rfl)
  have hv := liftedRows (Γ := Γ.bindFin k) (d := fun z => d z.1)
    (j := fun z => j z.1) (F := fun z => F z.1)
    (hn.liftFin k) (hk.liftFin k) (fun z => hp z.1) a ha
    (fun z => S z.1 (a z)) hs'
  have lists := Atom.Probe.collect (l := l)
    (fun i t => (S i t).map fun g => ((F i).lift t g).val.val) hl hv
  have h := reduceKernel hn F (fun i => (F i).lifted (S i) ++ (F i).rels) (by
    apply Word.congr (lists.append (relations F hs))
    intro i
    simp only [Frame.lifted,List.map_append,List.map_flatMap,List.map_map]
    rfl)
  apply Word.congr h
  intro i
  simp only [Frame.ambientList,List.map_map]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
