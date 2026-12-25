module

public import GIReduce.Abelian.Preliminary.Cover.Chart

@[expose] public section

/-!
# Point owners on direct preliminary charts

The ordinary frame uses one slot per row and a distinguished extra
slot for top points. A single layout supports both the unmodified
denotation and the residual quotient.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q] {n : ℕ}

structure Layout (C : Chart H Q I n) where
  owner : Fin n → Option I
  slots : H →* Equiv.Perm (Option I)
  equivariant : ∀ g y, owner (C.view.ρ.toPerm g y) = slots g (owner y)
  trivial : C.top.ker ≤ slots.ker
  fixed : ∀ g, slots g none = none

variable {C : Chart H Q I n} [DecidableEq I] {G : Type*} [Group G]
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (L : C.Layout) (h : C.Valid q π e)

structure Layout.Linked : Prop where
  pointwise : ∀ i (k : C.top.ker), (∀ y, L.owner y = some i → C.view.ρ.toPerm k.val y = y) →
    h.entry i k = 1
  conjugate : ∀ g (k : C.top.ker) i j, L.slots g (some i) = some j →
    q (C.clip (Direct.singleton j) (MulAut.conjNormal g k).val) =
      q g * q (C.clip (Direct.singleton i) k.val) * (q g)⁻¹

end GI.Abelian.Preliminary.Cover.Chart
