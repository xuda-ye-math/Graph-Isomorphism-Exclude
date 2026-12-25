module

public import GIMachine.First.Atom.Route.Compile
public import GIMachine.First.Atom.Primitive.Result

@[expose] public section

/-!
# Exact atom search in a bottom section

The primitive relay, block-kernel recursion, and faithful extraction
are all uniform word computations. The only visible inputs are the
degree and the ordered generators of the upper node.
-/

namespace GI.RAM.First.Atom

open Formula GI.Tables.Fixed

theorem primitive : Route.PrimitiveStep := @Route.Primitive.step

theorem pieces : PieceComputer := Route.pieces primitive

theorem faithful : FaithfulComputer := Route.faithful primitive

theorem finder : Finder := Route.compile primitive

theorem find {α : Type} {Γ : Context α} {d k : α → ℕ}
    (x : ∀ a, ImageTask (d a) (k a)) (U : ∀ a, Node (x a))
    (h : ∀ a, (Node.bot (x a)).group < (U a).group)
    (hn : Num Γ (fun a => (x a).b))
    (hg : Image.PermList Γ (fun a => (U a).gens.map (x a).P.subtype)) :
    Scan.Table Γ (fun a => ((Node.bot (x a)).findAtom (U a) (h a)).elem.val) :=
  Exposure.strict faithful x U h hn hg

end GI.RAM.First.Atom
