module

public import GIReduce.LogSquared.Positions.BlockMotionScalars

@[expose] public section

/-!
# Inner conjugations disappear on the product of the center fields
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {I : Type} (K : I → Type) [∀ i, Field (K i)] (d : I → ℕ)
    [∀ i, NeZero (d i)]

variable (f : ProductRing K d ≃+* ProductRing K d)
omit [∀ i, NeZero (d i)] in
theorem center_image (x : ∀ i, K i) :
    ∃ y, scalars K d y = f (scalars K d x) := by
  apply (central_iff K d _).mp
  apply Subring.mem_center_iff.mpr
  intro z
  obtain ⟨w,rfl⟩ := f.surjective z
  rw [← map_mul,← map_mul,Subring.mem_center_iff.mp
    ((central_iff K d _).mpr ⟨x,rfl⟩) w]

def centerMap : (∀ i, K i) →+* (∀ i, K i) where
  toFun x := (center_image K d f x).choose
  map_zero' := scalars_inj K d (by rw [(center_image K d f 0).choose_spec,map_zero,map_zero])
  map_one' := scalars_inj K d (by rw [(center_image K d f 1).choose_spec,map_one,map_one])
  map_add' x y := scalars_inj K d (by
    rw [(center_image K d f (x+y)).choose_spec,map_add,map_add,map_add,
      (center_image K d f x).choose_spec,(center_image K d f y).choose_spec])
  map_mul' x y := scalars_inj K d (by
    rw [(center_image K d f (x*y)).choose_spec,map_mul,map_mul,map_mul,
      (center_image K d f x).choose_spec,(center_image K d f y).choose_spec])

theorem center_spec (x : ∀ i, K i) :
    scalars K d (centerMap K d f x) = f (scalars K d x) :=
  (center_image K d f x).choose_spec

omit [∀ i, NeZero (d i)] in
theorem cancel_inner (u : (ProductRing K d)ˣ) (x : ∀ i, K i) :
    u.val * scalars K d x * (↑u⁻¹ : ProductRing K d) = scalars K d x := by
  rw [Subring.mem_center_iff.mp ((central_iff K d _).mpr ⟨x,rfl⟩) u.val,
    mul_assoc,Units.mul_inv,mul_one]

variable {G : Type} [Group G] {σ : G → ProductRing K d ≃+* ProductRing K d}
    {N : Subgroup G} (H : Law σ N)

include H in
theorem center_product (g h : G) (x : ∀ i, K i) :
    centerMap K d (σ h) (centerMap K d (σ g) x) = centerMap K d (σ (g*h)) x := by
  obtain ⟨u,hu⟩ := H.product g h
  apply scalars_inj K d
  rw [center_spec,center_spec,hu,← center_spec,cancel_inner]

include H in
theorem center_kernel (g : G) (hg : g ∈ N) (x : ∀ i, K i) :
    centerMap K d (σ g) x = x := by
  obtain ⟨u,hu⟩ := H.kernel g hg
  apply scalars_inj K d
  rw [center_spec,hu,cancel_inner]

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

