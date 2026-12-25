module

public import GIMachine.First.Atom.Primitive.Assemble
public import GIMachine.First.Atom.Grow.Dense
public import GIMachine.First.Atom.Probe.Search

@[expose] public section

/-!
# Complete local relay for a primitive action

Both auxiliary computations are supplied by concrete word expressions.
A successful probe makes no recursive request. Otherwise the relay
asks for exactly one normal piece on the punctured action and lifts
its generators back to the original points before recovery.
-/

namespace GI.RAM.First.Atom.Route.Primitive

open Formula Image

theorem step {α : Type} {Γ : Context α}
    (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (hp : ∀ a, (v a).D.ρ.Primitive) (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act)) :
    Relay Γ (fun a => (route (v a) (s a) (hs a) (hp a)).target)
      (fun a => packed (((v a).D.primitivePiece (s a) (hs a)
        (recursive (Fintype.card (v a).X)) (hp a)).gens.map (v a).act)) :=
  assemble (@Grow.densePiece) (@Probe.probe) v s hs hp hn hg

end GI.RAM.First.Atom.Route.Primitive
