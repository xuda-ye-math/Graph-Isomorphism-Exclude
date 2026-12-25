module

public import GIReduce.LogSquared.Positions.TreeDualImageJoined
public import GIReduce.Vector.Affine.Principal.Restore
public import GITheory.Vector.Affine.Principal.FieldAction

@[expose] public section

/-!
# The residual kernel commutes on every simple genuine prime-field action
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
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {p M : ℕ} [Fact p.Prime] {G H B V : Type} [Group G] [Group H] [Group B]
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Finite G]
    (f : G →* H) (δ : G →* B) (lay : ImageLayer f δ p M)
    (ρ : LinearRight (ZMod p) G V) (hs : ρ.Simple)

include hs in
theorem genuine_agree (hp : IsPGroup p δ.ker) {x y : G} (h : δ x = δ y) :
    ρ.act x = ρ.act y := by
  have hi : ∀ U : Submodule (ZMod p) V,
      (∀ g : G, ∀ v ∈ U, ρ.left g v ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hu
    apply hs U
    rintro g _ ⟨v,hv,rfl⟩
    simpa only [LinearRight.left_apply,inv_inv] using hu g⁻¹ v hv
  have hk : (x*y⁻¹)⁻¹ ∈ δ.ker := δ.ker.inv_mem
    (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,h,mul_inv_cancel]))
  apply LinearMap.ext
  intro v
  have he := primary_all ρ.left δ.ker hp hi _ hk v
  rw [LinearRight.left_apply,inv_inv] at he
  calc
    ρ.act x v = ρ.act (x*y⁻¹*y) v := by rw [inv_mul_cancel_right]
    _ = ρ.act y v := by rw [ρ.act_mul,he]

include hs lay in
theorem genuine_central {n : ℕ} (b : Basis (Fin n) (ZMod p) ρ.operators)
    (k : G) (hk : k ∈ f.ker) : ρ.act k ∈ ρ.commutant b := by
  rw [ρ.commutant_eq,ρ.intertwines_iff]
  intro g _
  have he : δ (k*g) = δ (g*k) := by rw [map_mul,map_mul,lay.central k hk g]
  exact LinearMap.ext fun v => by
    simpa only [mul_apply_eq_comp,ρ.act_mul] using
      LinearMap.congr_fun (genuine_agree δ ρ hs lay.primary he) v

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

