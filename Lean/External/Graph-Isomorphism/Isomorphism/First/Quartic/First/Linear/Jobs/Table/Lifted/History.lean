module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Progress

@[expose] public section

/-!
# The exact hierarchy script in the covering presentation

Every nonsingleton turn strictly decreases the size. Singleton
turns copy the final state without issuing any further requests.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

namespace Progress

variable {x : Instance} (t : Progress x)

def state : ℕ → Progress x
  | 0 => t
  | j+1 => (state j).next

theorem included (j : ℕ) (w : x.session.Request) (hw : x.session.used (t.state j).rest w) : x.session.used t.rest w := by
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
    x.session.result t.rest = x.session.reply (t.terminal.cell t.zero t.zero) := by
  have eq (j : ℕ) : x.session.result t.rest = x.session.result (t.state j).rest := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih.trans (t.state j).value
  refine (eq t.board.n).trans ?_
  change x.session.result (x.solve t.terminal t.endState.fixed) = _
  rw [x.last t.terminal t.endState.fixed t.endHeight]
  rfl

abbrev script (j : ℕ) := (t.state j).events

theorem history (n : ℕ) :
    x.session.visible t.rest = (List.range n).flatMap t.script ++ x.session.visible (t.state n).rest := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [ih,(t.state j).log,List.range_succ,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc]
    rfl

theorem full :
    (List.finRange t.board.n).flatMap (fun j => t.script j.val) = x.session.visible t.rest := by
  have eq : (List.finRange t.board.n).map Fin.val = List.range t.board.n := by
    apply List.ext_getElem <;> simp
  have empty : x.session.visible t.endState.rest = [] := by
    change x.session.visible (x.solve t.terminal t.endState.fixed) = []
    rw [x.last t.terminal t.endState.fixed t.endHeight]
    rfl
  rw [t.history t.board.n,empty,List.append_nil,←eq,List.flatMap_map]

end Progress

end GI.Quartic.TableRAM.Lifted
