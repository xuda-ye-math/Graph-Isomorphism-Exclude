module

public import GITheory.Group.Quotient

@[expose] public section

/-!
# Correlated sources of a preliminary intersection

The ambient group has a top map whose kernel is a product of the local
images. The first source covers every coordinate. The second source
allows independent choices in its top kernel. Neither assertion forces
the two sources to have equal top images.
-/

namespace GI.Abelian.Preliminary

variable {G Q I : Type*} [Group G] [Group Q] {K : I → Type*} [∀ i, Group (K i)]
  (π : G →* Q) (e : π.ker ≃* (∀ i, K i))

def Covers (A : Subgroup G) : Prop :=
  ∀ i (u : K i), ∃ a : π.ker, a.val ∈ A ∧ e a i = u

def Independent (B : Subgroup G) : Prop :=
  ∀ x : π.ker, (∀ i, ∃ y : π.ker, y.val ∈ B ∧ e y i = e x i) → x.val ∈ B

/-- The input after the common top coset has been translated to a subgroup. -/
structure Direct (A B : Subgroup G) (z : G) : Prop where
  covers : Covers π e A
  independent : Independent π e B
  common : A.map π = B.map π
  trivial : π z = 1

end GI.Abelian.Preliminary
