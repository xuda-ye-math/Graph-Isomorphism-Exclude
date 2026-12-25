module

public import GIMachine.First.Atom.Pointwise.Filter
public import GIMachine.First.Atom.Pointwise.Points
public import GIMachine.First.Atom.Strong.Domain

@[expose] public section

/-!
# Pointwise stabilizers by strong generation and prefix filtering

The points after the prefix also participate in strong generation.
The final filter uses only the requested prefix, with its original order.
-/

namespace GI.RAM.First.Atom.Pointwise

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)

theorem fastPointwise (xs ys : ∀ a, List (v a).X)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))
    (hy : Word Γ (fun a => Codec.nat.list.put ((ys a).map fun x => ((v a).e x).val))) :
    PermList Γ (fun a =>
      (Sift.fastPointwise (v a).D.ρ (xs a) (ys a) (s a)).map (v a).act) := by
  have hxy : Word Γ (fun a => Codec.nat.list.put
      (((xs a) ++ (ys a)).map fun x => ((v a).e x).val)) :=
    (concat hx hy).congr (fun a => by rw [List.map_append])
  have h := Strong.strongList v s (fun a => xs a ++ ys a) hn hs hxy
  exact fixMany v (fun a => Sift.strongList (v a).D.ρ (xs a ++ ys a) (s a)) xs hn h hx

end GI.RAM.First.Atom.Pointwise
