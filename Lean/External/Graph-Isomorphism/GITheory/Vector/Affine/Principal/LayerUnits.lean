module

public import GITheory.Vector.Affine.Principal.LayerProduct
public import GITheory.Vector.Affine.Principal.AbelianSize
public import GITheory.Vector.Affine.Principal.Annihilator

@[expose] public section

/-!
# The projective image of a layer

The kernel on the whole operator algebra consists exactly of those
elements represented by commutant scalars. This quotient works uniformly
for abelian and perfect layers.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open scoped commutatorElement

variable (J : Subgroup G)

def layerMap : J →* ρ.layerAlgebra J where
  toFun g := ⟨ρ.act g.val⁻¹,ρ.layer_mem (J.inv_mem g.property)⟩
  map_one' := Subtype.ext (by change ρ.act 1⁻¹ = 1; rw [inv_one,ρ.act_one_op])
  map_mul' g h := Subtype.ext (by
    change ρ.act (g.val*h.val)⁻¹ = ρ.act g.val⁻¹ * ρ.act h.val⁻¹
    rw [mul_inv_rev,ρ.act_mul_op])

def layerUnits := (ρ.layerMap J).toHomUnits

theorem layerUnits_apply (g : J) : (ρ.layerUnits J g).val.val = ρ.act g.val⁻¹ := rfl

def projected := ρ.adjoint.left.comp J.subtype

theorem adjoint_ker (g : G) :
    ρ.adjoint.left g = 1 ↔ ρ.act g ∈ ρ.intertwiners ⊤ := by
  have hl : ρ.adjoint.left g = 1 ↔ ∀ T, ρ.adjoint.act g T = T := by
    rw [← inv_inj,← map_inv,inv_one,LinearEquiv.ext_iff]
    simp only [left_apply,inv_inv]
    rfl
  rw [hl,ρ.intertwines_iff]
  constructor
  · exact fun h k _ => ((ρ.conjugate_fixed _ _).mp
      (congrArg Subtype.val (h ⟨_,ρ.act_mem k⟩))).symm
  · intro h T
    apply Subtype.ext
    apply (ρ.conjugate_fixed _ _).mpr
    have hl : ρ.operators ≤ Subalgebra.centralizer F {ρ.act g} := by
      apply Algebra.adjoin_le
      rintro _ ⟨k,rfl⟩
      apply (Subalgebra.mem_centralizer_iff _).mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact (h k (Subgroup.mem_top _)).symm
    exact (Subalgebra.mem_centralizer_iff _).mp (hl T.property) _ rfl

variable (he : IsField (ρ.intertwiners ⊤)) (hc : ρ.layerCenter J = ρ.intertwiners ⊤)

include hc in
theorem layer_central (g : J)
    (h : ∀ k, ρ.layerUnits J k * ρ.layerUnits J g = ρ.layerUnits J g * ρ.layerUnits J k) :
    (ρ.projected J).rangeRestrict g = 1 := by
  have hm : ρ.act g.val⁻¹ ∈ ρ.intertwiners ⊤ := by
    rw [← hc]
    refine (ρ.layer_center_iff J _).mpr ⟨ρ.layer_mem (J.inv_mem g.property),?_⟩
    apply ρ.centralizes_layer
    · exact fun z hz => ((ρ.intertwines_iff _ _).mp hz _ (Subgroup.mem_top _)).symm
    · intro k hk
      have ht : ρ.act k⁻¹⁻¹ * ρ.act g.val⁻¹ = ρ.act g.val⁻¹ * ρ.act k⁻¹⁻¹ :=
        congrArg (fun u : (ρ.layerAlgebra J)ˣ => u.val.val) (h (⟨k,hk⟩ : J)⁻¹)
      rwa [inv_inv] at ht
  have hh := (ρ.adjoint_ker _).mpr hm
  rw [map_inv,inv_eq_one] at hh
  exact Subtype.ext hh

include he hc in
theorem abelian_projected_size [Finite V] [Finite G] [Nontrivial V]
    (h : ∀ x y : J, ρ.act (⁅x,y⁆ : J).val⁻¹ ∈ ρ.intertwiners ⊤) :
    Nat.card (ρ.projected J).range ≤ ρ.slotDegree J := by
  let _ := he.toField
  let _ := ρ.overField J he
  have : Finite (End F V) := Finite.of_injective (fun T : End F V => (T : V → V))
    LinearMap.coe_injective
  have : Finite (ρ.projected J).range :=
    Finite.of_surjective _ (ρ.projected J).rangeRestrict_surjective
  rw [ρ.slotDegree_eq J he]
  exact GI.Vector.Affine.Slots.abelian_size (ρ.layerUnits J) (ρ.projected J).rangeRestrict
    (ρ.projected J).rangeRestrict_surjective (ρ.layer_central J hc)
    (fun x y => ⟨⟨_,h x y⟩,rfl⟩)

end GI.FiniteAlgebra.LinearRight
