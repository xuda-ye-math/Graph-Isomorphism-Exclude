module

public import GITheory.Auxiliary.SingleExponential.Components.Demand

@[expose] public section

/-!
# A fiber of children with an action of the parent stabilizer

Only the inclusion into the demand and the induced action enter the
local algebra problems. The ordered enumeration is supplied by the
parent projection.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue Ideals Aggregate

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand}

structure Fiber (A : Demand P R x y d) (i : (vertex P R d).Center)
    (N : Subgroup G) (k : ℕ) where
  z : Fin k → A.Index
  center : ∀ j, A.c (z j) = i
  action : RightAction N (Fin k)
  move : ∀ j g, z (action.act j g) = A.action.act (z j) g.val

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
