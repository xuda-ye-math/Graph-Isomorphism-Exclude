module

public import GIReduce.LogSquared.Positions.TreeDualImageTransport

@[expose] public section

/-!
# Subgroups, invariant subspaces and quotient spaces preserve the split condition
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
open Function GI.FiniteAlgebra GI.LogSquared.Classical.Natural Module Polynomial
variable {F V G H : Type} [Field F] [AddCommGroup V] [Module F V] [Group G] [Group H]
    (A : ProjectiveRight F G V) (f : G →* H) {n : ℕ}

variable {W B : Type} [AddCommGroup W] [Module F W] [Group B]
    (R : ProjectiveRight F G W)

theorem split_subgroup (h : SplitAction A f n) (i : B →* G) :
    SplitAction (A.comap i) (f.comp i) n where
  positive := h.positive
  exact_lifts x k hk := h.exact_lifts (i x) (i k) hk
  splits k hk := h.splits (i k) hk

theorem split_subspace (h : SplitAction A f n) (j : W →ₗ[F] V) (hi : Injective j)
    (he : ∀ g x, j (R.act g x) = A.act g (j x)) : SplitAction R f n where
  positive := h.positive
  exact_lifts g k hk x := by
    apply hi
    rw [he,he,he,he,h.exact_lifts g k hk]
  splits k hk := split_injection j hi (he k) (h.splits k hk)

theorem split_quotient (h : SplitAction A f n) (j : V →ₗ[F] W) (ho : Surjective j)
    (he : ∀ g x, j (A.act g x) = R.act g (j x)) : SplitAction R f n where
  positive := h.positive
  exact_lifts g k hk x := by
    obtain ⟨y,rfl⟩ := ho x
    rw [← he,← he,← he,← he,h.exact_lifts g k hk]
  splits k hk := split_surjection j ho (he k) (h.splits k hk)

theorem split_rescale (h : SplitAction A f n) (R' : ProjectiveRight F G V)
    (he : ∀ g, ∃ a : Fˣ, ∀ x, R'.act g x = (a : F) • A.act g x) :
    SplitAction R' f n where
  positive := h.positive
  exact_lifts g k hk x := by
    obtain ⟨a,ha⟩ := he g
    obtain ⟨b,hb⟩ := he k
    rw [ha,hb,hb,ha,map_smul,map_smul,h.exact_lifts g k hk,smul_comm]
  splits k hk := by
    obtain ⟨z,c,hz,hc⟩ := h.splits k hk
    obtain ⟨a,ha⟩ := he k
    refine ⟨z*a⁻¹,c,?_,hc⟩
    have hv : (R'.act k).toLinearMap = (a : F) • (A.act k).toLinearMap := LinearMap.ext ha
    rw [hv,Units.val_mul,← mul_smul,mul_assoc,Units.inv_mul,mul_one,hz]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

