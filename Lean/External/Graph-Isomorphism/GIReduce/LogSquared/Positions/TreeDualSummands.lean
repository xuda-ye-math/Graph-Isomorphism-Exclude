module

public import GIReduce.LogSquared.Positions.TreeDualDisjoint

@[expose] public section

/-!
# All moving atoms under the central cover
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


variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) [Finite V] [Finite G]
    {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    {p : G →* ∀ i, T i} {r : ℕ} [Group.IsPerfect G]
    [DecidableEq I] (D : ∀ i, Lift p (MonoidHom.mulSingle T i))

theorem moving_atoms (hz : p.ker ≤ center G)
    (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i)) (hw : Nat.card V ≤ 2^r)
    (hf : ∀ x, (∀ g, σ g x = x) → x = 0)
    (W : Submodule (Family.algebra σ) V) (ha : IsAtom W) :
    (∃! i, (onPart σ W).comp (D i).L.subtype ≠ 1) ∧
      r^3 ≤ Module.finrank F (W.restrictScalars F)^4 := by
  have hg := axes_generate hz D
  refine ⟨lift_unique D σ hg hl hf hw hz (axes_commute (T := T)) W ha,?_⟩
  exact inherited_dimension (σ := σ) (τ := fun i => (D i).L.subtype) (by simpa using hg)
    (lift_floor D hl) hf hw W ha

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

