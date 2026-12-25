module

public import GIReduce.LogSquared.Positions.BlockGrades

@[expose] public section

/-!
# A cyclic source bounds the dimension of section differences by evaluation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module
variable {A V W : Type} [Ring A] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] (F : Type) [Field F]
    [Module F W] [SMulCommClass A F W] [FiniteDimensional F W]

theorem inject_eval (v : V) (hv : ∀ x, ∃ a : A, a • v = x) :
    Function.Injective (fun f : V →ₗ[A] W => f v) := by
  intro f g he
  change f v = g v at he
  ext x
  obtain ⟨a,rfl⟩ := hv x
  rw [map_smul,map_smul,he]

theorem section_bound (v : V) (hv : ∀ x, ∃ a : A, a • v = x) :
    finrank F (V →ₗ[A] W) ≤ finrank F W := by
  let f : (V →ₗ[A] W) →ₗ[F] W := LinearMap.applyₗ' F v
  exact LinearMap.finrank_le_finrank_of_injective (f := f) (inject_eval v hv)

variable [Module F V] [FiniteDimensional F V]

omit [FiniteDimensional F W] in
theorem section_room (h : 0 < finrank F (V →ₗ[A] W)) : 0 < finrank F V := by
  by_contra hn
  have hs : Subsingleton V := not_nontrivial_iff_subsingleton.mp
    (fun he => hn (finrank_pos_iff.mpr he))
  have ht : Subsingleton (V →ₗ[A] W) := by
    constructor
    intro f g
    ext x
    rw [Subsingleton.elim x 0,map_zero,map_zero]
  exact (Nat.ne_of_gt h) (finrank_zero_of_subsingleton)

end Blocks

end Mixed
end GI.LogSquared.Positions
end

