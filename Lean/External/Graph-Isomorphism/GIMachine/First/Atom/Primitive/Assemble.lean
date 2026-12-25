module

public import GIMachine.First.Atom.Primitive.Dispatch

@[expose] public section

/-!
# Interface for the primitive branch

Only the pair probe and the dense recovery are needed to finish the
local relay. The first two point numbers and the flag for success
are computed from the original inputs.
-/

namespace GI.RAM.First.Atom.Route.Primitive

open Formula Image

def ProbeSearch : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    (x y : ∀ a, (v a).X),
    (∀ a, listGroup (s a) = ⊤) → (∀ a, (v a).D.ρ.Primitive) →
    Num Γ (fun a => (v a).n) →
    PermList Γ (fun a => (s a).map (v a).act) →
    Num Γ (fun a => ((v a).e (x a)).val) →
    Num Γ (fun a => ((v a).e (y a)).val) →
    PermList Γ (fun a => ((v a).D.probe (s a) (x a) (y a)).toList.map (v a).act)

theorem assemble (hr : Recovery) (ht : ProbeSearch) {α : Type} {Γ : Context α}
    (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (hp : ∀ a, (v a).D.ρ.Primitive) (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act)) :
    Relay Γ (fun a => (route (v a) (s a) (hs a) (hp a)).target)
      (fun a => packed (((v a).D.primitivePiece (s a) (hs a)
        (recursive (Fintype.card (v a).X)) (hp a)).gens.map (v a).act)) :=
  dispatch hr v s hs hp hn hg (ht v s (fun a => point (v a)) (fun a => (other (v a)).val)
    hs hp hn hg (point_num v) (other_num v))

end GI.RAM.First.Atom.Route.Primitive
