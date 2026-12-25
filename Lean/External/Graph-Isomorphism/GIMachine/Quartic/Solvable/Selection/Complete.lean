module

public import GIMachine.Quartic.Solvable.Selection.Program
public import GIMachine.Quartic.Solvable.Multiplicative.Program
public import GIMachine.Quartic.Solvable.Inspect.Result

@[expose] public section

/-!
# The effective selector on a numbered solvable frame

All three operations used at a stage are instantiated by their
verified formulas. The semantic requirement of positive dimension
is the domain of the selector.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula

variable {α : Type} {Γ : Context α} {F : α → Frame}

theorem Data.choose (h : Data Γ F) (hn : ∀ i, 0 < (F i).N.dimension) :
    Word Γ (fun i => (F i).decision ((F i).N.search (hn i)).decision) :=
  h.selectWith Multiplicative.available Inspect.available hn

theorem Selection.evaluator : Selection.Evaluator :=
  Selection.step evaluates Multiplicative.available Inspect.available

theorem Selection.Request.compile :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (q : Selection.Request) (s : State), high k s →
      RunsTo (P k) (s.set 0 q.input) (s.set 0 q.output) (A * (q.input.length + 1) ^ b) :=
  Selection.Request.program Multiplicative.available Inspect.available

end GI.RAM.First.Quartic.Inflation.Solvable
