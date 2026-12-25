module

public import GIReduce.LogSquared.Positions.TreeDualCentralLift

@[expose] public section

/-!
# Centrality on the original domain after correcting the inner action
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

open Function
variable {G L I : Type} [Group G] [Group L] {T : I → Type} [∀ i, Group (T i)]
    {b : ℕ}

namespace Site
variable (s : Site G L T b)

theorem vanishes (x : s.K) (hx : s.passive x.val = 1)
    (ht : s.p (s.read x) = 1) : ∃ a : center s.E, a.val.val = x.val :=
  ⟨⟨s.read x,s.central (MonoidHom.mem_ker.mpr ht)⟩,s.exact_read x hx⟩

theorem lift_center [Group.IsPerfect s.E] {B : Type} [Group B] (u : B →* G)
    (hu : Surjective u) (hz : u.ker ≤ center B) {x y : B} (hx : u x ∈ s.K)
    (a : center s.E) (ha : a.val.val = u y) : x*y = y*x := by
  let g : s.K := ⟨u x,hx⟩
  obtain ⟨z,hz'⟩ := hu (s.read g).val
  have h₁ : y*z = z*y := by
    apply lift_centralizes u hu hz s.E y _ z (hz'.symm ▸ (s.read g).property)
    intro t
    have he : t.val * a.val.val = a.val.val * t.val :=
      congrArg Subtype.val (mem_center_iff.mp a.property t)
    rw [← ha,← he]
    exact mul_inv_cancel_right _ _
  have h₂ : z⁻¹*x*y = y*(z⁻¹*x) := by
    apply lift_centralizes u hu hz s.E _ _ y (ha ▸ a.val.property)
    intro t
    rw [map_mul,map_inv,hz',mul_inv_rev,inv_inv]
    change (s.read g).val⁻¹ * g.val * t.val * (g.val⁻¹ * (s.read g).val) = _
    rw [← mul_assoc _ _ (s.read g).val,mul_assoc _ g.val t.val,
      mul_assoc _ (g.val * t.val) g.val⁻¹,s.correct g t,
      mul_assoc _ _ (s.read g).val,inv_mul_cancel_right,inv_mul_cancel_left]
  calc
    x*y = z*(z⁻¹*x*y) := by rw [← mul_assoc,mul_inv_cancel_left]
    _ = y*x := by rw [h₂,← mul_assoc,← h₁,mul_assoc,mul_inv_cancel_left]
end Site

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

