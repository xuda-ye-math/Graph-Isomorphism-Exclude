module

public import GIReduce.LogSquared.Positions.BlockMotionCenter

@[expose] public section

/-!
# An honest right action on central coordinates through the actual residual quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

structure FieldAction {I : Type} (K : I → Type) [∀ i, Field (K i)]
    (H : Type) [Group H] where
  send : H → (∀ i, K i) →+* (∀ i, K i)
  id : ∀ x, send 1 x = x
  mul : ∀ g h x, send (g*h) x = send h (send g x)

variable {I : Type} (K : I → Type) [∀ i, Field (K i)] (d : I → ℕ)
    [∀ i, NeZero (d i)]
variable {G : Type} [Group G] {σ : G → ProductRing K d ≃+* ProductRing K d}
    {N : Subgroup G} [N.Normal] (L : Law σ N)

include L in
theorem out_eq (g : G) (x : ∀ i, K i) :
    centerMap K d (σ (Quotient.out ((QuotientGroup.mk' N) g))) x =
      centerMap K d (σ g) x := by
  let a := Quotient.out ((QuotientGroup.mk' N) g)
  have hm : g⁻¹ * a ∈ N := QuotientGroup.eq.mp (Quotient.out_eq _).symm
  have h := center_product K d L g (g⁻¹*a) x
  rw [center_kernel K d L _ hm,mul_inv_cancel_left] at h
  exact h.symm

def through (L : Law σ N) : FieldAction K (G ⧸ N) where
  send u := centerMap K d (σ (Quotient.out u))
  id x := by
    rw [← map_one (QuotientGroup.mk' N),out_eq K d L,center_kernel K d L _ N.one_mem]
  mul a b x := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective N b
    rw [← map_mul,out_eq K d L,out_eq K d L,out_eq K d L,center_product K d L]

theorem through_apply (g : G) (x : ∀ i, K i) :
    scalars K d ((through K d L).send (QuotientGroup.mk' N g) x) =
      σ g (scalars K d x) := by
  change scalars K d (centerMap K d _ x) = _
  rw [out_eq K d L,center_spec]

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

