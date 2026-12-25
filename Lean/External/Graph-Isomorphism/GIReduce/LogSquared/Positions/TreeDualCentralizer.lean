module

public import GIReduce.LogSquared.Positions.TreeDualRestriction
public import GIReduce.LogSquared.Positions.TreeDualAtom

@[expose] public section

/-!
# The centralizer estimate without extending scalars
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

open Module
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    [Group G] (σ : G →* (V ≃ₗ[F] V)) [IsSemisimpleModule (Family.algebra σ) V] {r : ℕ}

theorem end_bound (hw : Nat.card V ≤ 2^r)
    (hi : ∀ W : Submodule (Family.algebra σ) V, IsAtom W →
      2^(sectionBits r) < Nat.card (onPart σ W).range) :
    Nat.card (End (Family.algebra σ) V)^r.sqrt ≤ Nat.card V := by
  let R := Family.algebra σ
  have hm : ∀ Y : Submodule R V, IsAtom Y → Nat.card (Y →ₗ[R] V)^r.sqrt ≤ Nat.card Y := by
    intro Y hy
    have : IsSimpleModule R Y := isSimpleModule_iff_isAtom.mpr hy
    exact hom_bound (R := ↥R) (W := ↥Y) (V := V) hw (large_columns σ Y hw (hi Y hy))
  have ht : Nat.card (↥(⊤ : Submodule R V) →ₗ[R] V)^r.sqrt ≤ Nat.card (↥(⊤ : Submodule R V)) := by
    apply extend_atoms σ (fun W => Nat.card (W →ₗ[R] V)^r.sqrt ≤ Nat.card W)
    · have : Subsingleton (↥(⊥ : Submodule R V) →ₗ[R] V) :=
        ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero,map_zero]⟩
      let _ : Unique (↥(⊥ : Submodule R V) →ₗ[R] V) := uniqueOfSubsingleton 0
      rw [Nat.card_unique,one_pow]
      exact Nat.card_pos
    intro X Y hx hy hd
    refine (Nat.pow_le_pow_left (maps_join X Y) _).trans ?_
    rw [mul_pow,card_join σ hd]
    exact Nat.mul_le_mul hx (hm Y hy)
  rw [Nat.card_congr (Submodule.topEquiv : (⊤ : Submodule R V) ≃ₗ[R] V).toEquiv] at ht
  exact (Nat.pow_le_pow_left (top_maps (R := ↥R) (V := V)) _).trans ht

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

