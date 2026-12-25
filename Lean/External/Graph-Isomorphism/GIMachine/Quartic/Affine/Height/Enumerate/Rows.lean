module

public import GIMachine.Quartic.Affine.Height.Interface
public import GIMachine.First.Image.Conditional
public import GIMachine.First.Labels.Transform
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Framed lists of simple projections

The degree of a target may vary from one row to the next. Frame each
row independently so the displayed matrices can be read back at their
original indices. Concatenating the rows preserves duplicates.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate

open Formula Image GI.Height.Compute GI.Vector.Affine.Search

open GI.RAM.Quartic.Aligned.Common

def row (v : Atom.View) (s : List v.G) (y : MapAt v) : Bits :=
  Codec.nat.put (target y).n ++
    (Codec.permutation (target y).n).list.put (s.map (action y))

def rows (v : Atom.View) (s : List v.G) (l : List (MapAt v)) : Bits :=
  Codec.nat.put l.length ++ l.flatMap (fun y => Driver.frame (row v s y))

variable {α : Type} {Γ : Context α} {v : α → Atom.View} {s : ∀ a, List (v a).G}
    {l : ∀ a, List (MapAt (v a))}

theorem write (h : Visible Γ v s l) :
    Word Γ (fun a => rows (v a) (s a) (l a)) := by
  have hw := Word.tabulateFin h.count
    (f := fun a i => Driver.frame (row (v a) (s a) ((l a).get i)))
    (Fields.frame_word (h.items.degree.put.append h.items.images))
  apply (h.count.put.append hw).congr
  intro a
  rw [rows,List.flatMap_def]
  exact congrArg (fun z => Codec.nat.put (l a).length ++ List.flatten z)
    (List.ofFn_getElem_eq_map (l a) (fun y => Driver.frame (row (v a) (s a) y)))

theorem read (h : Word Γ (fun a => rows (v a) (s a) (l a))) :
    Visible Γ v s l := by
  let m := fun a => (l a).length
  have hw : Word Γ (fun a => GI.RAM.Quartic.Aligned.Common.fields
      ((l a).map (row (v a) (s a)))) := by
    apply (Labels.readNat h).2.congr
    intro a
    rw [GI.RAM.Quartic.Aligned.Common.fields,List.flatMap_map]
  have hr : Word (Γ.bindFin m) (fun z => row (v z.1) (s z.1) ((l z.1).get z.2)) := by
    apply (Fields.read_word (hw.liftFin m) (Num.finIndex Γ m)).congr
    intro z
    rw [Fields.read_fields _ _ (by rw [List.length_map]; exact z.2.isLt),List.getElem_map]
    rfl
  exact ⟨(Labels.readNat h).1, (Labels.readNat hr).1, (Labels.readNat hr).2⟩

theorem empty (v : α → Atom.View) (s : ∀ a, List (v a).G) :
    Visible Γ v s (fun _ => []) :=
  read (Word.const _ (Codec.nat.put 0))

theorem change_list {l' : ∀ a, List (MapAt (v a))} (h : Visible Γ v s l)
    (he : ∀ a, l a = l' a) : Visible Γ v s l' := funext he ▸ h

theorem branch {P : α → Prop} (hp : Num Γ (fun a => bit (P a)))
    (yes : Visible (Γ.reindex (@Subtype.val α P)) (fun z => v z.1)
      (fun z => s z.1) (fun z => l z.1))
    (no : Visible (Γ.reindex (@Subtype.val α (fun a => ¬P a))) (fun z => v z.1)
      (fun z => s z.1) (fun z => l z.1)) : Visible Γ v s l :=
  read (cases_word hp (write yes) (write no))

theorem collect {m : α → ℕ} (hm : Num Γ m)
    (f : ∀ a, ℕ → List (MapAt (v a)))
    (hf : Visible (Γ.bindFin m) (fun z => v z.1) (fun z => s z.1)
      (fun z => f z.1 z.2.val)) :
    Visible Γ v s (fun a => (List.range (m a)).flatMap (f a)) := by
  have hn : Num Γ (fun a => ((List.range (m a)).flatMap (f a)).length) := by
    apply (Num.sumFin hm (f := fun a i => (f a i.val).length) hf.count).congr
    intro a
    rw [List.length_flatMap,← Fin.sum_ofFn]
    apply congrArg List.sum
    apply List.ext_getElem
    · simp
    intro i hi hi'
    simp
  have hw := Word.tabulateFin hm
    (f := fun a i => (f a i.val).flatMap (fun y => Driver.frame (row (v a) (s a) y)))
    (Labels.readNat (write hf)).2
  apply read
  apply (hn.put.append hw).congr
  intro a
  rw [rows,List.flatMap_assoc,flatMap_range _ (fun i =>
    (f a i).flatMap (fun y => Driver.frame (row (v a) (s a) y)))]

end GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate
