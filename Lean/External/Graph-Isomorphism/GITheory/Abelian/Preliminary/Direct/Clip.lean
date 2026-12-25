module

public import GITheory.Abelian.Preliminary.Input

@[expose] public section

/-!
# Restricting a chart kernel element to selected coordinates

The operation is defined on the whole chart and its specification
is needed only when the input denotes a top-kernel element.
-/

namespace GI.Abelian.Preliminary

variable {H G Q I : Type*} [Group H] [Group G] [Group Q]
    {K : I → Type*} [∀ i, Group (K i)]

def Clips (q : H →* G) (π : G →* Q) (e : π.ker ≃* (∀ i, K i))
    (clip : (I → Bool) → H → H) : Prop :=
  ∀ b x (hx : π (q x) = 1), ∃ y : π.ker, y.val = q (clip b x) ∧
    ∀ i, e y i = if b i then e ⟨q x,hx⟩ i else 1

end GI.Abelian.Preliminary
