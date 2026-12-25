module

public import GIReduce.LogSquared.Positions.TreeDualInherited

@[expose] public section

/-!
# The size and permutation degree of an inherited simple image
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

open Function Module GI.LogSquared.Models Discrepancy
variable {F V T : Type} [Field F] [AddCommGroup V] [Module F V] [Group T]
    {J : Subgroup (V ≃ₗ[F] V)} (q : J →* T)

theorem scalar_order [Finite V] (hi : Irreducible J.subtype) :
    Nat.card (center J) ≤ Nat.card V := by
  have := hi.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  let ev (z : center J) := z.val.val x
  apply Nat.card_le_card_of_injective ev
  intro z w he
  let U := LinearMap.ker (z.val.val.toLinearMap - w.val.val.toLinearMap)
  have hU (y : V) : y ∈ U ↔ z.val.val y = w.val.val y :=
    LinearMap.mem_ker.trans sub_eq_zero
  have hs : StableSpace J.subtype U := by
    intro g y hy
    rw [hU] at hy ⊢
    have ha (a : center J) : a.val.val (g.val y) = g.val (a.val.val y) :=
      DFunLike.congr_fun (congrArg J.subtype (mem_center_iff.mp a.property g).symm) y
    exact (ha z).trans ((congrArg g.val hy).trans (ha w).symm)
  have ht := (hi.invariant U hs).resolve_left
    (fun hz => hx (show x ∈ (⊥ : Submodule F V) from hz ▸ (hU x).mpr he))
  exact Subtype.ext (Subtype.ext (LinearEquiv.ext fun y => (hU y).mp
    (by rw [ht]; exact Submodule.mem_top)))

theorem image_degree [Finite V] [IsSimpleGroup T] (ho : Surjective q) :
    EmbedsSym (Nat.card V) T := by
  let f : J →* Equiv.Perm V :=
    { toFun := fun g => g.val.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hi : Injective f := fun _ _ h => Subtype.ext (LinearEquiv.ext fun y => congrArg (fun e : Equiv.Perm V => e y) h)
  exact (IsSection.of_maps f hi q ho).embedsSym_perm le_rfl

theorem natural_width [Finite V] [Finite F] [IsSimpleGroup T] {p n : ℕ}
    (ho : Surjective q) (C : NaturalCover T p n) :
    n ≤ 32 * (finrank F V * Nat.clog 2 (Nat.card F)) := by
  have h := log_budget Finite.one_lt_card (C.sizes.vectors (image_degree q ho))
  rw [C.cost] at h
  exact h.trans (Nat.mul_le_mul_left 32 (Nat.clog_le_of_le_pow (space_bits F V)))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

