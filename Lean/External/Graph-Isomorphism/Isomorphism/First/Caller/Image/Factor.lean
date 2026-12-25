module

public import Isomorphism.First.Caller.Image.Finder
public import GIMachine.First.Image.Factor

@[expose] public section

/-!
# The first-factor routine of the prefix engine

Substituting the joint and split prices specializes the generic descent
to the engine actually called by the table service. No price object
appears on the machine tape.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables

theorem finder_program_of_atom (hf : First.Atom.Finder) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k {d a : ℕ}
      (r : Rates) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut.{0} d a)
      (x : Fixed.ImageTask d 10) (s : State), First.high k s →
      let F := ((Fixed.Prefix.engine r hd aut).first.choose x).1
      RunsTo (P k) (s.set 0 (finderInput x)) (s.set 0 (firstData F))
        (A * (Fixed.SplitWork.threshold x+2)^b) := by
  obtain ⟨P,A,b,run⟩ := First.Image.Factor.program hf
  refine ⟨P,A,b,?_⟩
  intro k d a r hd aut x s hh
  exact run k ⟨d,10,x,Fixed.Prefix.jointRates r a,Fixed.Prefix.splitRates r a⟩ s hh

theorem finder_exists_of_atom (hf : First.Atom.Finder) : Nonempty FinderRoutine := by
  obtain ⟨P,A,b,run⟩ := finder_program_of_atom hf
  exact ⟨P,fun _ => A,b,fun k _ _ r hd aut x s _ => run k r hd aut x s⟩

noncomputable def finderOfAtom (hf : First.Atom.Finder) : FinderRoutine :=
  Classical.choice (finder_exists_of_atom hf)

end GI.Graph.FirstPlans.Frame.Layers
