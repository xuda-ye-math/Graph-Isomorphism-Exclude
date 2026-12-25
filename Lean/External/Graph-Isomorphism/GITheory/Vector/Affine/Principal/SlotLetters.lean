module

public import GITheory.Vector.Affine.Principal.AlternatingDegree

@[expose] public section

/-! # Alternating letters per active algebra -/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open GI.Vector.Affine.Slots

variable (J : Subgroup G) (he : IsField (ρ.intertwiners ⊤))
    (hc : ρ.layerCenter J = ρ.intertwiners ⊤)

include he hc in
theorem slot_letters [Finite V] {M : Type*} [Group M] {n : ℕ} (q : J →* M)
    (hq : Function.Surjective q) (hk : ∀ g : J, q g = 1 ↔ ρ.adjoint.left g.val = 1)
    (e : alternatingGroup (Fin n) ≃* M) : n / 5 ≤ ρ.slotDegree J ^ 2 := by
  let _ := he.toField
  let _ := ρ.overField J he
  have : Finite (End F V) := Finite.of_injective (fun T : End F V => (T : V → V))
    LinearMap.coe_injective
  rw [ρ.slotDegree_eq J he]
  let t := (conjugation (ρ.intertwiners ⊤)).comp (ρ.layerUnits J)
  refine alternating_quotient t q hq (fun g => ?_) e
  have h₁ : ρ.adjoint.left g.val = 1 ↔ ρ.adjoint.left g.val⁻¹ = 1 := by
    rw [map_inv,inv_eq_one]
  conv_rhs => rw [hk,h₁,ρ.adjoint_ker,← hc,ρ.layer_center_iff]
  change conjugation (ρ.intertwiners ⊤) (ρ.layerUnits J g) = 1 ↔ _
  rw [conjugation_eq_one]
  rw [and_iff_right (ρ.layer_mem (J.inv_mem g.property))]
  exact ⟨fun h y hy => congrArg Subtype.val (h ⟨y,hy⟩),
    fun h y => Subtype.ext (h y.val y.property)⟩

end GI.FiniteAlgebra.LinearRight
