module

public import GIReduce.LogSquared.Positions.TreeDualFactorial
public import GIReduce.LogSquared.Positions.TreeDualPrimitive

@[expose] public section

/-!
# Small irreducible groups with any system of imprimitivity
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

variable {F : Type} [Field F] [Finite F] {u c z : ℕ}

theorem irreducible_bound (bound : Simple.OuterOrder.{0} c)
    (V : Type) [AddCommGroup V] [Module F V] [Finite V]
    (H : Subgroup (V ≃ₗ[F] V)) (hi : Irreducible H.subtype)
    (hs : Small (u^2) H) (hd : Module.finrank F V ≤ 2^z) :
    2^z * Nat.card H ≤ Nat.card V ^ (z + primitiveRate c u) := by
  classical
  by_cases h : ∀ t, 2 ≤ t → IsEmpty (Linear.Blocks H t)
  · have := hi.nontrivial
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left Finite.one_lt_card _)
      (primitive_bound bound ⟨hi,h⟩ hs)
  push Not at h
  obtain ⟨t,ht,⟨B⟩⟩ := h
  apply product_bound B ht ((block_count B).trans hd)
  intro i
  have hlt := B.smaller ht i
  have hr := (hs.subgroup (B.fixer i)).section_of
    (IsSection.of_surjective _ (B.restrict i).rangeRestrict_surjective)
  let _ : Module.Finite F V := Module.Finite.of_finite
  exact irreducible_bound bound (B.space i) (B.restrict i).range (B.irreducible i hi).range
    hr ((B.space i).finrank_le.trans hd)
termination_by Nat.card V

theorem irreducible_image (bound : Simple.OuterOrder.{0} c) {G V : Type}
    [Group G] [AddCommGroup V] [Module F V] [Finite V]
    (σ : G →* (V ≃ₗ[F] V)) (hi : Irreducible σ)
    (hs : Small (u^2) G) (hd : Module.finrank F V ≤ 2^z) :
    Nat.card σ.range ≤ Nat.card V ^ (z + primitiveRate c u) :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^z)).trans
    (irreducible_bound bound V σ.range hi.range
      (hs.section_of (IsSection.of_surjective _ σ.rangeRestrict_surjective)) hd)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

