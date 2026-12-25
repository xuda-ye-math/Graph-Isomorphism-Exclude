module

public import GIReduce.LogSquared.Positions.TreeDualImageBudget

@[expose] public section

/-!
# A complete comparison plan with the cubic kernel charge
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function GI.FiniteAlgebra GI.LogSquared.Classical.Natural
variable {G H Q U : Type} [Group G] [Group H] [Group Q] [Group U]
    {p M : ℕ} (f : G →* H) (δ : G →* Q)
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (A : ProjectiveRight F G V)


variable (h : ImageLayer f δ p M) (hs : scalarOn δ A)

open Module GI.Service GI.LogSquared.Coordinates
variable {b : ℕ} (a : Basis (Fin b) F V) [DecidableEq F]
    (s : List f.ker) (hs₀ : listGroup s = ⊤)
local notation "L₀" => commutingPart f δ A h hs

variable (roots : List G) (ht : listGroup roots = ⊤)
    {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (U W : Submodule F V) (k E : Type) [Field k] [Field E] [Algebra F E]
    [Algebra k F] [Algebra k E] [IsScalarTower k F E]
    {J : Type} {R : J → Type} {fee : J → ℕ}

include ht hs₀ in
def imagePlan (hd : finrank F E ≤ M^2)
    (branches : ∀ t, Cut.Plan R fee (extendedSet A E U W L₀ t)
      (Cut.charge (finrank k E) (U.baseChange E))) :
    Cut.Plan R fee (spaceSet A U W) (M^3 * Cut.charge (finrank k F) U) := by
  let _ := Finite.of_injective _ D.faithful
  have l := image_lists f δ A h hs a s hs₀ roots ht
  let rs := imageTails f δ A h hs a s hs₀ roots
  exact Cut.widen
    (rightPlan (spaceSet A U W) L₀ (extendedSet A E U W L₀)
      (fun t x => extended_translate A E U W L₀ x t) rs l.1.covers D
      (space_closed A U W) branches)
    (sweep_size E k U l.2 hd)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

