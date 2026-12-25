module

public import GIMachine.Auxiliary.SingleExponential.Components.Plane
public import GIReduce.Auxiliary.Normalization.Combine

@[expose] public section

/-!
# A priced batch of translated fixed comparisons

All requests have the same parent and the same charged orbit
parameter. Their stabilizers and translated targets are independent.
The answer at an index is interpreted on that stabilizer before
being shifted back to the original label group.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

structure Request (p : ℕ) [Fact p.Prime] (G : Type) [Group G] where
  K : Subgroup G
  l : List K
  top : listGroup l = ⊤
  B : Plane p K

structure Schedule (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (m c : ℕ) where
  t : ℕ
  ht : 2 ≤ t
  n : ℕ
  count : n ≤ t ^ c
  request : Fin n → Request p G
  small : ∀ j, t * (request j).B.dimension ^ 2 ≤ m ^ 2
  room : ∀ j, (request j).B.ambient.1 ≤ m ^ 12

variable {p m c : ℕ} [Fact p.Prime] {G X : Type} [Group G]

abbrev Schedule.Replies (s : Schedule p G m c) :=
  ∀ j, GI.Auxiliary.Normalization.Output (s.request j).B.goal

def Request.entry [DecidableEq G] [Fintype X] [DecidableEq X]
    (r : Request p G) (D : Tables.Subset.Domain X) (π : G →* Equiv.Perm X)
    (inj : Function.Injective π) : Entry :=
  r.B.entry D (π.comp r.K.subtype) (inj.comp r.K.subtype_injective) r.l r.top

end GI.RAM.Auxiliary.SingleExponential.Components
