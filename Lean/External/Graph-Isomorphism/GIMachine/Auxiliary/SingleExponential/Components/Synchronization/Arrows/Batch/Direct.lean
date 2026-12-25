module

public import GIMachine.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Request

@[expose] public section

/-!
# An indexed batch of ordinary subgroup comparisons

The comparison keeps the parent permutation domain. A request can
change the subgroup, the ordered generators and the coefficient field.
Each answer is interpreted before restoring the movement of its branch.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Position.Batches

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]

structure Direct (q : Comparison p G X W) (M c : ℕ) where
  t : ℕ
  ht : 2 ≤ t
  n : ℕ
  count : n ≤ t ^ c
  m : ℕ
  N : Fin n → Subgroup G
  l : ∀ j, List (N j)
  S : ∀ j, Set (N j)
  request : ∀ j, Request q (N j) (l j) (S j) m
  small : ∀ j, t * (request j).job.dimension ^ 2 ≤ M ^ 2

namespace Direct

variable {q : Comparison p G X W} {M c : ℕ} (s : Direct q M c)

abbrev job (j : Fin s.n) := (s.request j).job

abbrev Replies := ∀ j, GI.Auxiliary.Normalization.Output (s.S j)

end Direct

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
