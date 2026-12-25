module

public import GIMachine.First.Atom.View

@[expose] public section

/-!
# Point numbers at recursive calls

A quotient orders classes by the last occurrence in its source list.
A slice keeps the relative order of its surviving points. Numbering
either of these domain lists by position preserves that exact order.
-/

noncomputable section

namespace GI.RAM.First.Atom.View

open GI.Service

variable {X : Type} [Fintype X] [DecidableEq X]
    (l : List X) (hn : l.Nodup) (hl : ∀ x, x ∈ l)

include hn hl in
theorem list_size : l.length = Fintype.card X := by
  rw [← List.toFinset_card_of_nodup hn, show l.toFinset = Finset.univ from
    Finset.eq_univ_of_forall (fun x => List.mem_toFinset.mpr (hl x)), Finset.card_univ]

def number : X ≃ Fin (Fintype.card X) where
  toFun x := ⟨l.idxOf x, by rw [← list_size l hn hl]; exact List.idxOf_lt_length_of_mem (hl x)⟩
  invFun i := l.get ⟨i.val, by rw [list_size l hn hl]; exact i.isLt⟩
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf hn ⟨i.val, by rw [list_size l hn hl]; exact i.isLt⟩)

theorem number_val (x : X) : (number l hn hl x).val = l.idxOf x := rfl

theorem number_order : l.map (number l hn hl) = List.finRange (Fintype.card X) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_finRange, list_size l hn hl]
  intro i hi hi'
  rw [List.getElem_map, List.getElem_finRange]
  exact Fin.ext (List.get_idxOf hn ⟨i, by simpa using hi⟩)

variable {G : Type} [Group G] [DecidableEq G]

def ofDomain (D : Domain G X) : View where
  G := G
  X := X
  D := D
  n := Fintype.card X
  e := number D.points D.nodup D.covers
  order := number_order _ _ _

theorem ofDomain_val (D : Domain G X) (x : X) :
    ((ofDomain D).e x).val = D.points.idxOf x := rfl

theorem index (v : View) (x : v.X) : (v.e x).val = v.D.points.idxOf x := by
  have hx : v.D.points.idxOf x < v.D.points.length :=
    List.idxOf_lt_length_of_mem (v.D.covers x)
  have hi : v.D.points.idxOf x < (v.D.points.map v.e).length := by simpa using hx
  have he : (v.D.points.map v.e)[v.D.points.idxOf x] = v.e x := by
    rw [List.getElem_map, List.getElem_idxOf hx]
  simp only [v.order, List.getElem_finRange] at he
  exact congrArg Fin.val he.symm

end GI.RAM.First.Atom.View
