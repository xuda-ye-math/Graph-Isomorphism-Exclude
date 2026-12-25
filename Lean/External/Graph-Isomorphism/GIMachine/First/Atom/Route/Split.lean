module

public import GIMachine.First.Atom.Route.Slice

@[expose] public section

/-!
# Selecting the recursive side of a stable partition

Only the computed pointwise kernel is tested. The two branches
receive the corresponding restricted semantic families, allowing each
one to use a different group and a different point type.
-/

noncomputable section

namespace GI.RAM.First.Atom.Route.Stable

open Formula GI.Service Image

theorem step {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (p : ∀ a, (v a).X → Prop) [∀ a, DecidablePred (p a)]
    (h : ∀ a, (v a).D.Stable (p a))
    (hx : ∀ a, ∃ x, p a x) (hy : ∀ a, ∃ y, ¬p a y)
    (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun y => GI.Graph.bit (p a y))))
    (hts : PermList Γ (fun a => ((v a).D.fixedPart (s a) (p a)).map (v a).act)) :
    Relay Γ (fun a => (route (v a) (s a) (hs a) (p a) (h a) (hx a) (hy a)).target)
      (fun a => packed ((result (v a) (s a) (hs a) (p a) (h a) (hx a) (hy a)).gens.map
        (v a).act)) := by
  let q := fun a => Service.trivial ((v a).D.fixedPart (s a) (p a)) = true
  have test : Num Γ (fun a => Image.bit (q a)) :=
    Grow.trivial v (fun a => (v a).D.fixedPart (s a) (p a)) hn hts
  apply Relay.branch test
  · let i := @Subtype.val α q
    exact @on_left _ _ (v ∘ i) (fun a => inferInstanceAs (Nontrivial (v (i a)).G))
      (fun a => s (i a)) (fun a => hs (i a)) (fun a => p (i a))
      (fun a => inferInstanceAs (DecidablePred (p (i a))))
      (fun a => h (i a)) (fun a => hx (i a)) (fun a => hy (i a))
      (hn.reindex i) (hg.reindex i) (hp.reindex i) Subtype.property
  let i := @Subtype.val α (fun a => ¬q a)
  exact @on_right _ _ (v ∘ i) (fun a => inferInstanceAs (Nontrivial (v (i a)).G))
    (fun a => s (i a)) (fun a => hs (i a)) (fun a => p (i a))
    (fun a => inferInstanceAs (DecidablePred (p (i a))))
    (fun a => h (i a)) (fun a => hx (i a)) (fun a => hy (i a))
    (hn.reindex i) (hg.reindex i) (hp.reindex i) Subtype.property (hts.reindex i)

end GI.RAM.First.Atom.Route.Stable
