module

public import Isomorphism.Quartic.Affine.Digit.Cursor
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# Forward implementation of the restart recursion
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open GI.Faithful GI.FiniteAlgebra.Dispatch
open GI.Vector.Affine.Frame.Restriction

variable {i : ℕ}

def EnumerationAdvances (i : ℕ) (E : GI.Vector.Affine.Short.Engine) :=
  ∀ {α : Type} (z : α → Case i) (q : ∀ a, (z a).M.G) (k : ℕ),
    GI.RAM.QuarticProjection.Inflation.Linear.Flow k (fun a => (z a).d) (fun a => (z a).enumerationCap)
      (fun a => (z a).live (q a)) (fun a => (z a).advance E (q a))

end GI.RAM.First.Quartic.Inflation.Affine.Digit
