module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Progress

@[expose] public section

/-!
# The exact script of a fixed number of hierarchy turns

A finished state repeats without asking a question. After the initial
row count many turns only the singleton cell remains. The history
identity keeps both the order of all requests and the final answer.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Session.Progress

open GI.Tables GI.RAM GI.RAM.Formula
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {x : Session} {k : ℕ} {hd : 5 ≤ x.d} {M : PrimitiveService x.r x.d k}
    (t : Progress hd M)

def state : ℕ → Progress hd M
  | 0 => t
  | j+1 => (state j).next

theorem included (j : ℕ) (w : x.Request) (hw : x.used (t.state j).rest w) : x.used t.rest w := by
  induction j with
  | zero => exact hw
  | succ j ih => exact ih ((t.state j).subset w hw)

theorem height (j : ℕ) : (t.state j).board.n + j ≤ t.board.n ∨ (t.state j).board.n = 1 := by
  induction j with
  | zero => exact .inl le_rfl
  | succ j ih =>
    let u := t.state j
    change u.next.board.n + (j+1) ≤ t.board.n ∨ u.next.board.n = 1
    by_cases h : 2 ≤ u.board.n
    · rw [next,dite_eq_left h]
      have lower := u.decrease h
      change u.board.n + j ≤ t.board.n ∨ u.board.n = 1 at ih
      omega
    · rw [next,dite_eq_right h]
      exact .inr (by have := u.board.positive; omega)

abbrev endState := t.state t.board.n
abbrev terminal := t.endState.board

theorem endHeight : ¬ 2 ≤ t.terminal.n := by
  have h := t.height t.board.n
  change ¬ 2 ≤ (t.state t.board.n).board.n
  omega

abbrev zero : Fin t.terminal.n := ⟨0,t.terminal.positive⟩

theorem finalCell :
    x.result t.rest = x.reply (t.terminal.cell t.zero t.zero) := by
  have eq (j : ℕ) : x.result t.rest = x.result (t.state j).rest := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih.trans (t.state j).value
  refine (eq t.board.n).trans ?_
  change x.result (t.terminal.solve hd M) = _
  rw [t.terminal.last hd M t.endHeight]
  rfl

abbrev script (j : ℕ) := (t.state j).events

theorem history (n : ℕ) :
    x.visible t.rest = (List.range n).flatMap t.script ++ x.visible (t.state n).rest := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [ih,(t.state j).log,List.range_succ,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc]
    rfl

theorem full :
    (List.finRange t.board.n).flatMap (fun j => t.script j.val) = x.visible t.rest := by
  have eq : (List.finRange t.board.n).map Fin.val = List.range t.board.n := by
    apply List.ext_getElem <;> simp
  have empty : x.visible t.endState.rest = [] := by
    change x.visible (t.terminal.solve hd M) = []
    rw [t.terminal.last hd M t.endHeight]
    rfl
  rw [t.history t.board.n,empty,List.append_nil,←eq,List.flatMap_map]

end GI.Quartic.TableRAM.Session.Progress

