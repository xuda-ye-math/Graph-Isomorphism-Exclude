module

public import GIReduce.Bound.Inflation.Services
public import GIReduce.Bound.Inflation.Price

@[expose] public section

/-!
# Eliminating the projection oracle

The original ordinary service receives exactly the same task and
price constraints. The projection call itself is implemented by a
normal chain with a bounded affine routine and a uniform family of
direct solvers. The direct solver on the main path uses the original
parameter, with the domain exponent restricted to its first bound.
-/

namespace GI.Faithful.Inflated

def parameters (p : Parameters) (a b e : ℕ) : Parameters :=
  {p with layers := price p.index a b e p.direct}

namespace Services

variable {p : Parameters} {d a b : ℕ} (A : ∀ d, 5 ≤ d → Services p d a b)
    (hc : ∀ d hd, (A d hd).Correct) (hp : ∀ d hd, (A d hd).Priced)
    (hd : 5 ≤ d) (ord : Simple.ExceptionalOrder.{0} d a) (e : ℕ)

def access : Access d p.index a b e where
  hd := hd
  order := ord
  direct := family A
  correct := family_correct A hc
  affine := (A d hd).affine
  priced := (hp d hd).affine

def lower : OrdinaryServices (parameters p a b e) d where
  cut := ⟨(A d hd).cut.expand⟩
  ordinary := ⟨(A d hd).ordinary.expand⟩
  projection := projection (access A hc hp hd ord e)
  direct := restrict (A d hd).direct (le_max_left _ _)

theorem lower_correct : (lower A hc hp hd ord e).Correct where
  cut := (hc d hd).cut
  ordinary := (hc d hd).ordinary
  projection := projection_correct _
  direct := restrict_correct (le_max_left _ _) (hc d hd).direct

theorem lower_priced : (lower A hc hp hd ord e).Priced where
  cut := (hp d hd).cut
  ordinary := (hp d hd).ordinary
  projection := projection_priced _ (family_priced A hp)
  direct := restrict_priced (le_max_left _ _) (hp d hd).direct

end Services
end GI.Faithful.Inflated
