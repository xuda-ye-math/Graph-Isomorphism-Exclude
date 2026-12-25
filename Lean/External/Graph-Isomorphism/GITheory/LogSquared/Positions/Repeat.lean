module

public import GITheory.LogSquared.Positions.Rows
public import GITheory.Group.Services.Search.Domain

@[expose] public section

/-!
# Sift after each local vector or covector test using a common faithful domain
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

open GI.Service
namespace Tests
variable {G X M : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (D : Domain G X) (S : M → Subgroup G) (step : M → List G → List G)

def loop : List M → List G → List G
  | [],s => D.reduce s
  | m :: l,s => D.reduce (step m (loop l s))

theorem loop_bound (l : List M) (s : List G) :
    (loop D step l s).length ≤ (Fintype.card X)^2 := by
  cases l <;> exact D.reduce_bound _

theorem loop_eq (ok : ∀ m s, listGroup (step m s) = listGroup s ⊓ S m)
    (l : List M) (s : List G) :
    listGroup (loop D step l s) = listGroup s ⊓ all S l := by
  induction l with
  | nil => rw [loop,D.reduce_eq,all,inf_top_eq]
  | cons m l ih =>
    rw [loop,D.reduce_eq,ok,ih,all,inf_assoc,inf_comm (all S l)]

end Tests

end GI.LogSquared.Positions
end

