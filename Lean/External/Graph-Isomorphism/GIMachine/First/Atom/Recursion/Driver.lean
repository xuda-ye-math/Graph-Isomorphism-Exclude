module

public import GIMachine.Graph.Rooted.Formula.Iterate

@[expose] public section

/-!
# One recursive request per step

The job index can include a carrier type. A formula only needs a family
of such jobs over the input type of its context. The descending step
computes the next request. The returning step combines the current
request with the next response.
-/

namespace GI.RAM.First.Atom.Recursion

open Formula

structure Driver (J : Type 1) where
  request : J → Bits
  response : J → Bits
  next : J → J
  rank : J → ℕ
  cap : J → ℕ
  decrease : ∀ x, rank x ≠ 0 → rank (next x) < rank x
  stable : ∀ x, rank x = 0 → next x = x
  terminal : ∀ x, rank x = 0 → response x = []
  space : ∀ x, cap (next x) ≤ cap x
  smallIn : ∀ x, (request x).length ≤ cap x
  smallOut : ∀ x, (response x).length ≤ cap x
  down : ∀ {α : Type} {Γ : Context α} (x : α → J),
    Word Γ (fun a => request (x a)) →
    Word Γ (fun a => request (next (x a)))
  up : ∀ {α : Type} {Γ : Context α} (x : α → J),
    Word Γ (fun a => request (x a)) →
    Word Γ (fun a => response (next (x a))) →
    Word Γ (fun a => response (x a))

end GI.RAM.First.Atom.Recursion
