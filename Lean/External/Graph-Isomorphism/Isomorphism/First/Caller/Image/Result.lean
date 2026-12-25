module

public import Isomorphism.First.Caller.Image.Factor
public import GIMachine.First.Atom.Result

@[expose] public section

/-!
# Executing the first normal factor of the prefix engine

The atom implementation discharges the remaining search premise. The
same register program handles every task and every valid pricing choice.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables

noncomputable def finderRoutine : FinderRoutine := finderOfAtom First.Atom.finder

theorem finder_program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k {d a : ℕ}
      (r : Rates) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut.{0} d a)
      (x : Fixed.ImageTask d 10) (s : State), First.high k s →
      let F := ((Fixed.Prefix.engine r hd aut).first.choose x).1
      RunsTo (P k) (s.set 0 (finderInput x)) (s.set 0 (firstData F))
        (A * (Fixed.SplitWork.threshold x+2)^b) :=
  finder_program_of_atom First.Atom.finder

end GI.Graph.FirstPlans.Frame.Layers
