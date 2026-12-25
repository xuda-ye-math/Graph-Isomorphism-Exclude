module

public import GIMachine.First.Image.Lists
public import GIReduce.Table.Fixed.Estimates.Search.Atom

@[expose] public section

/-!
# Atom search at the bottom of a prefix section

The input consists of the degree and the visible list of upper
generators. The output is the permutation of the specific atom selected
by the fixed prefix algorithm.
-/

namespace GI.RAM.First.Atom

open Formula GI.Tables.Fixed

structure Finder : Prop where
  find : ∀ {α : Type} {Γ : Context α} {d k : α → ℕ}
    (x : ∀ a, ImageTask (d a) (k a)) (U : ∀ a, Node (x a))
    (h : ∀ a, (Node.bot (x a)).Hard (U a)),
    Num Γ (fun a => (x a).b) →
    Image.PermList Γ (fun a => (U a).gens.map (x a).P.subtype) →
    Scan.Table Γ (fun a => (((Node.bot (x a)).findAtom (U a) (h a).strict).elem).val)

end GI.RAM.First.Atom
