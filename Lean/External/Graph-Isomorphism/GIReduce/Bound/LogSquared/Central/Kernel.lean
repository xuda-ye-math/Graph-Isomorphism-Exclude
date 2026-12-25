module

public import GIReduce.Bound.LogSquared.Central.Union
public import GITheory.Group.Maps.Actions

@[expose] public section

/-!
# Recovering the exact centralizer on the layer algebra

Fixing the roster fixes each representative. Conversely, every
point of the roster comes from the layer, even though it may have
been reached by a conjugator outside the layer.
-/

set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra Subgroup Module
variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)
open GI.Vector.Affine GI.Tables GI.Tables.Fixed GI.Sift
variable [Finite G] [Finite V] (J : Subgroup G) [J.Normal]
    [DecidableEq (V ≃ₗ[F] V)] (s : List G) (m : ℕ)
variable [DecidableEq (ρ.operators ≃ₗ[F] ρ.operators)] (l : List J)
    (he : IsField (ρ.intertwiners ⊤)) (hs : listGroup s = ⊤) (hl : listGroup l = ⊤)
    (hm : Nat.card (ρ.projected J).range ≤ m)

omit [Finite G] [Finite V] [DecidableEq (V ≃ₗ[F] V)] [DecidableEq (ρ.operators ≃ₗ[F] ρ.operators)] in
theorem fixed (g u : G) :
    (moves ρ).act (ρ.left.rangeRestrict u) g = ρ.left.rangeRestrict u ↔
    ρ.left g * ρ.left u = ρ.left u * ρ.left g := by
  rw [Subtype.ext_iff]
  change (ρ.left g)⁻¹ * ρ.left u * ρ.left g = ρ.left u ↔ _
  rw [mul_assoc,inv_mul_eq_iff_eq_mul,eq_comm]

include hl in
theorem kernel :
    (roster ρ J s m l he hs hm).action.toPerm.ker = (ρ.layerAction J).ker := by
  let R := roster ρ J s m l he hs hm
  ext g
  rw [RightAction.ker_iff_fixed,ρ.layerAction_left]
  constructor
  · intro h
    apply centralizes ρ J l m hl hm
    intro u hu
    obtain ⟨i,hi⟩ := List.get_of_mem (full ρ J s m l he hs hm u hu)
    change R.atRow i = _ at hi
    apply (fixed _ _ _).mp
    rw [← hi,← R.equivariant,h]
  · intro h i
    apply R.injective
    rw [R.equivariant]
    obtain ⟨u,hu,heq⟩ := inside ρ J s m l he hs hm _ (R.atRow_mem i)
    rw [← heq]
    exact (fixed _ _ _).mpr (h u hu)

end GI.LogSquared.Central
