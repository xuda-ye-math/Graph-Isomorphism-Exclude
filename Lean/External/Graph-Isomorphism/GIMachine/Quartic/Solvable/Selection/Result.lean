module

public import GIMachine.Quartic.Solvable.Selection.Step
public import GIMachine.Quartic.Solvable.Selection.Run
public import GIMachine.Quartic.Solvable.Evaluate.Result

@[expose] public section

/-!
# The group side of the solvable selector

The formula reconstructs the ordered decision of the original search.
It uses the linear inspection procedure and the multiplicative
preimage procedure as separate inputs. The linear action evaluator
is already supplied by the numbered frame implementation.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula

variable {α : Type} {Γ : Context α} {F : α → Frame}

theorem Data.chooseWith (h : Data Γ F) (ev : Evaluates) (av : Multiplicative.Available)
    (ins : Inspect.Available) (hn : ∀ i, 0 < (F i).N.dimension) :
    Word Γ (fun i => (F i).decision ((F i).N.search (hn i)).decision) :=
  Selection.run (Selection.step ev av ins) h hn

theorem Data.selectWith (h : Data Γ F) (av : Multiplicative.Available)
    (ins : Inspect.Available) (hn : ∀ i, 0 < (F i).N.dimension) :
    Word Γ (fun i => (F i).decision ((F i).N.search (hn i)).decision) :=
  h.chooseWith evaluates av ins hn

end GI.RAM.First.Quartic.Inflation.Solvable
