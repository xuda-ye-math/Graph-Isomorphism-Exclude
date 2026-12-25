module

public import GIReduce.LogSquared.Positions.TreeDualRetract

@[expose] public section

/-!
# One restriction and the two images before taking diagonals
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

structure Site (G L : Type) [Group G] [Group L] {I : Type} (T : I → Type)
    [∀ i, Group (T i)] (b : ℕ) where
  E : Subgroup G
  K : Subgroup G
  normalE : E.Normal
  normalK : K.Normal
  inside : E ≤ K
  passive : G →* L
  kills : E ≤ passive.ker
  read : K →* E
  exact_read : ∀ x, passive x.val = 1 → (read x).val = x.val
  p : E →* ∀ i, T i
  onto : Surjective p
  central : p.ker ≤ center E
  quotient : @Small b (G ⧸ E) (by let _ := normalE; infer_instance)
  light : Small b L
  large : ∀ i, 2^b < Nat.card (T i)

attribute [instance] Site.normalK Site.normalE

namespace Site
variable (s : Site G L T b)

theorem read_eq (x : s.E) : s.read (inclusion s.inside x) = x :=
  Subtype.ext (s.exact_read _ (MonoidHom.mem_ker.mp (s.kills x.property)))

theorem correct (x : s.K) (a : s.E) :
    x.val * a.val * x.val⁻¹ = (s.read x).val * a.val * (s.read x).val⁻¹ := by
  let z := x * inclusion s.inside a * x⁻¹
  have hz : s.passive z.val = 1 := by
    change s.passive (x.val * a.val * x.val⁻¹) = 1
    rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp (s.kills a.property),mul_one,mul_inv_cancel]
  refine (s.exact_read z hz).symm.trans ?_
  rw [show z = x * inclusion s.inside a * x⁻¹ from rfl,map_mul,map_mul,map_inv,s.read_eq]
  rfl

theorem small : Small b (G ⧸ s.K) := by
  apply s.quotient.section_of
  exact IsSection.of_surjective _ (QuotientGroup.lift_surjective_of_surjective s.E _
    (QuotientGroup.mk'_surjective s.K) (fun x hx => (QuotientGroup.eq_one_iff x).mpr (s.inside hx)))
end Site

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

