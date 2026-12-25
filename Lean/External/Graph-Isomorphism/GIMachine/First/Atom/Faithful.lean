module

public import GIMachine.First.Atom.View

@[expose] public section

/-!
# Visible output of a faithful atom computation

The element is measured in the order of the input domain. The exact
atom is required, including the choices made by its search.
-/

namespace GI.RAM.First.Atom

open Formula

def FaithfulComputer : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤),
    Num Γ (fun a => (v a).n) →
    Image.PermList Γ (fun a => (s a).map (v a).act) →
    Scan.Table Γ (fun a => (v a).act ((v a).D.faithfulAtom (s a) (hs a)).val)

end GI.RAM.First.Atom
