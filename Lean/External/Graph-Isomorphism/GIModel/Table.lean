module

public import GIModel.Action

@[expose] public section

/-!
# Compatible tables

Compatibility includes the three-entry law. It already forces each individual
entry to be empty or a coset, by taking the same row and column three times.
-/

namespace GI

/-- A table of constraints on a single acting group element. -/
abbrev Table (G X : Type*) := X → X → Set G

variable {G X C : Type*} [Group G]

/-- The common rectangle rule for square and bipartite tables. -/
def Rectangle {I J : Type*} (T : I → J → Set G) : Prop :=
  ∀ ⦃i i' j j' g h k⦄, g ∈ T i j → h ∈ T i' j → k ∈ T i' j' → g * h⁻¹ * k ∈ T i j'

/-- The row action need not be faithful. -/
structure Compatible (ρ : RightAction G X) (T : Table G X) : Prop where
  moves : ∀ ⦃i j g⦄, g ∈ T i j → ρ.act i g = j
  ternary : Rectangle T

/-- One element must meet the constraints of every row at once. -/
def Matches (ρ : RightAction G X) (T : Table G X) : Set G :=
  {g | ∀ i, g ∈ T i (ρ.act i g)}

/-- A color-preserving transporter table. -/
def stringTable (ρ : RightAction G X) (a b : X → C) : Table G X :=
  fun i j => {g | ρ.act i g = j ∧ a i = b j}

end GI
