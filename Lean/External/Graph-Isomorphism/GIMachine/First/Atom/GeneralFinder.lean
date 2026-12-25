module

public import GIMachine.First.Atom.Finder

@[expose] public section

/-!
# Visible atom search in an arbitrary strict section

Both nodes supply ordered generators in the ambient permutation
action. The algorithm returns the exact representative selected by
the quotient search, including its lift through the denominator.
-/

namespace GI.RAM.First.Atom

open Formula GI.Tables.Fixed

structure GeneralFinder : Prop where
  find : ∀ {α : Type} {Γ : Context α} {d k : α → ℕ}
    (x : ∀ a, ImageTask (d a) (k a)) (B U : ∀ a, Node (x a))
    (h : ∀ a, (B a).group < (U a).group),
    Num Γ (fun a => (x a).b) →
    Image.PermList Γ (fun a => (B a).gens.map (x a).P.subtype) →
    Image.PermList Γ (fun a => (U a).gens.map (x a).P.subtype) →
    Scan.Table Γ (fun a => ((B a).findAtom (U a) (h a)).elem.val)

theorem GeneralFinder.bottom (g : GeneralFinder) : Finder where
  find x U h hn hu := g.find x (fun a => Node.bot (x a)) U (fun a => (h a).strict) hn
    (Image.PermList.empty (fun a => (x a).b)) hu

end GI.RAM.First.Atom
