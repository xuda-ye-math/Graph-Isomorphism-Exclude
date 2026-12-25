module

public import Isomorphism.First.Quartic.Ordinary.Residual.Driver

@[expose] public section

/-!
# Visit counts and charges at reachable nodes

Visit counts decrease strictly on the recorded trace. Local costs
decrease weakly when the one-step body charges every visit it lists.
The latter condition is needed because a list supplied separately
from a query could otherwise include an unexecuted call.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Reach

open GI.Tasks

universe u v

variable {B : Branch.{u,v,0}} {Q : Type} {R : Q → Type}
    {P : B.Program R} {f : ∀ z, R z} {root x : B.Node}

theorem count_step (y : B.Child x) (hy : y ∈ P.trace x f) :
    P.count f (B.next x y) < P.count f x := by
  rw [P.unfold_count x f]
  have h := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun z => P.count f (B.next x z)) hy)
  exact Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_left (by decide))

theorem count (hx : Reach P f root x) : P.count f x ≤ P.count f root := by
  induction hx with
  | root => exact le_rfl
  | next _ y hy ih => exact (count_step y hy).le.trans ih

def Charged (P : B.Program R) (f : ∀ z, R z) (x : B.Node) : Prop :=
  ∀ y ∈ P.trace x f, (P.recall x y).localCost f ≤ (P.execute x).localCost f

theorem cost (hx : Reach P f root x)
    (pay : ∀ a, Reach P f root a → Charged P f a) :
    (P.execute x).localCost f ≤ (P.execute root).localCost f := by
  induction hx with
  | root => exact le_rfl
  | next prev y hy ih => exact (pay _ prev y hy).trans ih

end GI.Quartic.OrdinaryRAM.Reach
