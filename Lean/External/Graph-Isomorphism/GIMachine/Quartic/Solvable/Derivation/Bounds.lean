module

public import GIMachine.Quartic.Solvable.Derivation.Interface

@[expose] public section

/-!
# Structural bounds for a certified computation

The allowance for the number of transitions can grow at the root
alone. Increasing the allowed packet length also requires passing
the larger bound to both children of every branch.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Derivation.Trace

variable {R : Rule → Prop} {room r n m : ℕ} {x y : Bits}
    (t : Trace R room n x y)

include t

theorem positive : 1 ≤ n := by
  cases t with
  | leaf _ _ _ _ h => exact h
  | branch _ _ _ _ _ _ h => omega

theorem smallIn : x.length ≤ room := by
  cases t with
  | leaf _ h _ _ _ => exact h
  | branch _ h _ _ _ _ _ => exact h

theorem smallOut : y.length ≤ room := by
  cases t with
  | leaf _ _ h _ _ => exact h
  | branch _ _ h _ _ _ _ => exact h

theorem mono (h : n ≤ m) : Trace R room m x y := by
  cases t with
  | leaf v a b e l => exact .leaf v a b e (l.trans h)
  | branch v a b e i j l => exact .branch v a b e i j (l.trans h)

theorem grow (h : room ≤ r) : Trace R r n x y := by
  induction t with
  | leaf v a b e l => exact .leaf v (a.trans h) (b.trans h) e l
  | branch v a b e _ _ l i j => exact .branch v (a.trans h) (b.trans h) e i j l

end GI.RAM.First.Quartic.Inflation.Solvable.Derivation.Trace
