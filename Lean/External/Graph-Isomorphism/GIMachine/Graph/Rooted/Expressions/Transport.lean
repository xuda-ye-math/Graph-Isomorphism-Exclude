module

public import GIMachine.Graph.Rooted.Expressions.Picture
public import GIMachine.Graph.Rooted.Expressions.Table
public import GIReduce.Graph.Rooted.Transport

@[expose] public section

/-!
# Computing the lifted action on flags and vertices

The formula for an old generator matches equal local ranks in two
fibers. A local swap acts only when its flags have equal sources.
-/

namespace GI.Graph.Rooted.Picture.Computable

open GI.RAM.Formula

variable {α : Type} {Γ : Context α} {p : α → Picture} {t : α → Table}
variable {u : α → ℕ → ℕ} {s i : α → ℕ}

theorem liftImage (h : Picture.Computable Γ p) (hu : Num Γ.bind (fun z => u z.1 z.2))
    (hi : Num Γ i) : Num Γ (fun x => (p x).liftImage (u x) (i x)) := by
  have a := h.source hi
  have b := h.oldDomain.select (hu.subst (h.oldDomain.rank a))
  have r := (h.fiber a).rank (h.target hi)
  exact h.arcs.rank (cell_num h.order b ((h.fiber b).select r))

theorem swapImage (h : Picture.Computable Γ p) (hs : Num Γ s) (hi : Num Γ i) :
    Num Γ (fun x => (p x).swapImage (s x) (i x)) := by
  have a := row_num h.arcs.size hs
  have b := col_num h.arcs.size hs
  have swap := Num.iteEq hi a b (Num.iteEq hi b a hi)
  exact Num.iteEq (h.source a) (h.source b) swap hi

theorem flagImage (h : Picture.Computable Γ p) (ht : Table.Computable Γ t)
    (hs : Num Γ s) (hi : Num Γ i) :
    Num Γ (fun x => (p x).flagImage (t x) (s x) (i x)) := by
  have left := h.liftImage (u := fun x => (t x).image (s x)) (ht.row hs) hi
  have right := h.swapImage (hs.sub ht.count) hi
  exact (Num.iteLt hs ht.count left right).congr (fun _ => by simp only [Picture.flagImage, ite_apply])

theorem above (h : Picture.Computable Γ p) (ht : Table.Computable Γ t)
    (hs : Num Γ s) (hi : Num Γ i) :
    Num Γ (fun x => (p x).above (t x) (s x) (i x)) := by
  have old := Num.iteLt hs ht.count (ht.image hs hi) hi
  have size := h.oldDomain.size
  exact Num.iteLt hi size old (size.add (h.flagImage ht hs (hi.sub size)))

end GI.Graph.Rooted.Picture.Computable
