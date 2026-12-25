module

public import GIReduce.Bound.Enumeration.Ordinary.Model
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Support
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Grid
public import Isomorphism.First.Alternative.Short.Pullback.Pick

@[expose] public section

/-!
# The entry chosen by a top permutation

The top permutation fixes the destination in every row. A positive
answer gives both a representative lift and a list for the local
kernel. Empty answers contribute the identity and an empty list.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus.Data

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Quartic.OrdinaryRAM.Regular.Rows.Panel (atIndex index_value collect)

variable {α : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    {t : ∀ a, Linked.Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}
    (h : Data Γ t)
include h

variable (q : ∀ a, Q a) (hq : Scan.Table Γ (fun a => (t a).numbered.action (q a)))
include hq

theorem pick : Scan.Table Γ (fun a => (t a).cover ((t a).pick (q a))) :=
  Affine.TopOnly.Columns.pick (fun a => (t a).cover) (fun a => (t a).numbered.action)
    (fun a => (t a).S.top) (fun a => (t a).generators) h.degree h.topDegree h.cover h.top q hq

theorem select (z : ∀ a, Answer (G a))
    (hz : Word Γ (fun a => QuarticJoined.reply (t a).coverNumbered (z a))) :
    Scan.Table Γ (fun a => (t a).cover ((t a).select (z a) (q a))) := by
  let u := fun a => (t a).cover
  let v := fun a => (t a).numbered.action
  let l := fun a => Solvable.generators (z a)
  let g := fun a => Solvable.representative (z a)
  obtain ⟨hl,hg⟩ := Solvable.parts u z h.degree hz
  have hw := ShortRead.Pullback.representative u v (fun a => (t a).faithful)
    (fun a => (t a).numbered.injective) (fun a => (t a).S.top) l h.degree h.topDegree
    hl (h.quotient.transfer l hl) g q hg (h.quotient.element g hg) hq
  apply Word.congr (hz.iteTop hw (Scan.Table.identity h.degree))
  intro a
  dsimp only [g,l]
  cases z a with
  | none => simp only [Linked.Input.select,map_one]; rfl
  | some x => rfl

variable {M : ∀ a, Fin (k a) → Fin (k a) → Answer (G a)}
    (hw : Word Γ (fun a => matrix (t a) (M a)))
include hw

theorem chosen (i : ∀ a, Fin (k a)) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => QuarticJoined.reply (t a).coverNumbered
      (M a (i a) ((t a).S.rows.act (i a) (q a)))) := by
  apply (h.cells hw).cell i _ hi
  exact (((h.rowAction.element q hq).inv h.rowCount).apply (j := i) hi).congr
    (fun a => congrArg Fin.val (RightAction.inv_toPerm_apply _ _ _))

theorem correction (i : ∀ a, Fin (k a)) (hi : Num Γ (fun a => (i a).val)) :
    Scan.Table Γ (fun a => (t a).cover
      ((t a).S.correction ((t a).operations (M a)) (q a) (i a))) := by
  have hz := h.select q hq _ (h.chosen q hq hw i hi)
  apply h.adjust i hi (fun a => (t a).S.difference ((t a).operations (M a)) (q a) (i a))
  apply Word.congr (hz.mul ((h.pick q hq).inv h.degree) h.degree)
  intro a
  simp only [System.difference,Linked.Input.operations,map_mul,map_inv]

theorem localList (i : ∀ a, Fin (k a)) (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a => ((t a).localList (M a) (q a) (i a)).map (t a).cover) := by
  let z := fun a => M a (i a) ((t a).S.rows.act (i a) (q a))
  have hz := h.chosen q hq hw i hi
  have hl := (Solvable.parts (fun a => (t a).cover) z h.degree hz).1
  have hf := h.fix (fun a => Solvable.generators (z a)) hl _ (h.other i hi)
  apply Word.congr (hz.iteTop hf (PermList.empty m))
  intro a
  dsimp only [z,Linked.Input.localList]
  cases M a (i a) ((t a).S.rows.act (i a) (q a)) <;> rfl

theorem kernel : PermList Γ (fun a => ((t a).kernel (M a) (q a)).map (t a).cover) := by
  let l := fun a => (List.finRange (k a)).length
  have hl := (h.liftFin l).localList (fun z => q z.1) (hq.liftFin l)
    (hw.liftFin l) (fun z => atIndex z.2) (index_value k)
  have all := collect (fun a i => ((t a).localList (M a) (q a) i).map (t a).cover)
    h.rowCount hl
  apply Word.congr (h.hidden.append all)
  intro a
  simp only [Linked.Input.kernel,List.map_append,List.map_flatMap]

end GI.RAM.Quartic.Focus.Data

