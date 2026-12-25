module

public import GIReduce.Bound.Small.Cut

@[expose] public section

/-!
# Terminal blocks of a faithful cut

An invariant partition carries two separate numerical estimates,
one for its kernel acting locally and one for the quotient permuting
the blocks. The action and kernel lists belong to the original cover.
-/

namespace GI.Faithful

open GI.Bound

variable {d : ℕ}

structure Terminal (x : Input d) (p : Monomial) where
  m : ℕ
  length : m ≤ x.degree
  cell : Fin x.degree → Fin m
  onto : Function.Surjective cell
  action : RightAction x.cover.group (Fin m)
  equivariant : ∀ i g, cell ((RightAction.ofPerm x.cover.group.subtype).act i g) =
    action.act (cell i) g
  small : ∀ a, (Nat.card {i // cell i = a})^2 ≤ x.degree
  gens : List x.cover.group
  generated : listGroup gens = action.toPerm.ker
  short : gens.length ≤ x.degree^2
  top : (Nat.clog 2 (Nat.card (x.cover.group ⧸ action.toPerm.ker)) + 1)^2 ≤
    x.degree * (p.eval (Scales.mk d).P (logSize x.degree + 1))^2

end GI.Faithful
