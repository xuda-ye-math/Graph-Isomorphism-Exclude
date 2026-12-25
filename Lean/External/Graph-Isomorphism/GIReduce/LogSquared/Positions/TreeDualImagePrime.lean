module

public import GIReduce.LogSquared.Positions.TreeDualImageChoice

@[expose] public section

/-!
# Choose one extension for all cosets in an irreducible comparison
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


variable (h : ImageLayer f δ p M) [Finite G] [Finite F] [Module.Finite F V] [Fact p.Prime] [CharP F p]
    (hi : InnerIrreducible A (MonoidHom.id G))

open Module GI.Service GI.LogSquared.Coordinates
variable {b : ℕ} (a : Basis (Fin b) F V) [DecidableEq F]
    (s : List f.ker) (hs₀ : listGroup s = ⊤)
local notation "L₀" => commutingPart f δ A h (primary_projective δ A h.primary hi)

variable (roots : List G) (ht : listGroup roots = ⊤)
    {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (U W : Submodule F V) (k : Type) [Field k] [Algebra k F]
    {J : Type} {R : J → Type} {fee : J → ℕ}


include ht hs₀ in
def irreduciblePlan
    (branches : ∀ (E : Type) [Field E] [Finite E] [Algebra F E] [Algebra k E]
      [IsScalarTower k F E], finrank F E ≤ M^2 →
      SplitAction ((extendAction A E).comap (L₀).subtype) (f.comp (L₀).subtype)
        (Nat.card (f.ker.map δ)) →
      ∀ t, Cut.Plan R fee (extendedSet A E U W L₀ t)
        (Cut.charge (finrank k E) (U.baseChange E))) :
    Cut.Plan R fee (spaceSet A U W) (M^3 * Cut.charge (finrank k F) U) := by
  have hs := primary_projective δ A h.primary hi
  have ex := cut_splits f δ A h hs
  let d := ex.choose
  let _ : NeZero d := ⟨ex.choose_spec.1.ne'⟩
  let E := FiniteField.Extension F p d
  have he : finrank F E = d := FiniteField.finrank_extension F p d
  have hd := he.le.trans ex.choose_spec.2.1
  let _ : Algebra k E := Algebra.compHom E (algebraMap k F)
  let _ : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact imagePlan f δ A h hs a s hs₀ roots ht D U W k E hd
    (branches E hd (ex.choose_spec.2.2 E he))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

