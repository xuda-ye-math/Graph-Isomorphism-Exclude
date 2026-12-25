module

public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Radical
public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Part
public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Price
public import GITheory.Vector.Homogeneous.Quartic.ClassTwo.Index
public import GITheory.Vector.Homogeneous.Quartic.Scalar.Index
public import GITheory.Vector.Homogeneous.Quartic.Residual.Order

@[expose] public section

/-!
# The cyclic subgroup in the homogeneous case

All restrictions tested here are normal in the ambient group. In particular,
the ambient group need not preserve a chosen simple copy. A relative core
reduces the problem to three estimates on that one copy.
-/

namespace GI.Quartic

open GI.FiniteAlgebra GI.Abelian.Types Module Subgroup

variable {G F U : Type} [Group G] [Finite G] [Field F] [AddCommGroup U]
    [Module F U] [Finite U] [Nontrivial U] {K : Subgroup G} [K.Normal] {d : ℕ}
    {ρ : LinearRight F K U} {σ : K →* (U ≃ₗ[F] U)}
    (hg : GammaHat d K) (hf : Function.Injective σ) (hs : ρ.Simple)
    (ha : ∀ g, ρ.act g = (σ g⁻¹).toLinearMap)
    (h1 : ∀ D : Subgroup K, (D.map K.subtype).Normal → Subsingleton (Index ρ D))

include hg hf hs ha h1

theorem RelativeCore.cyclic {A E : Subgroup K} (h : RelativeCore K A E) :
    IsCyclic A ∧ Nat.clog 2 A.index ≤ 2^12 * (d + 2 + Nat.clog 2 (finrank F U + 1))^3 := by
  have := h.abelian
  have := h.stable
  have : A.Normal := Normal.of_map_subtype h.base
  have : E.Normal := Normal.of_map_subtype h.stable
  have hi := scalar_injective hs (h1 A h.base) ha
  obtain ⟨R,_,_,φ,hφ⟩ := scalar_map σ hf A hi
  refine ⟨isCyclic_of_injective_ringHom φ hφ,?_⟩
  have hc := scalar_index_le σ hf A hi
  have hq := scalar_layer_card σ hf A hi E h.le h.central h.comm h.center
  have htwo := (class_two_index A E h.le h.central h.center φ hφ).trans
    (Nat.mul_le_mul_right _ hc)
  let C := centralizer (E : Set K)
  have : (C.map K.subtype).Normal := ambient_centralizer
  let p := QuotientGroup.mk' (A.subgroupOf C)
  have ho : Function.Surjective p := QuotientGroup.mk'_surjective _
  have hbound := residual_bound K C p ho h.central_ker h.radicalFree σ
    (fun D hn => by
      have : D.Normal := Normal.of_map_subtype hn
      exact faithful_submodule hs (h1 D hn) ha hf)
    hf (GammaHat.of_surjective p ho (hg.subgroup C))
  apply cyclic_price_cubic hq
  rw [← relIndex_mul_index h.central]
  exact Nat.mul_le_mul hbound htwo

theorem cyclic_of_one_type :
    ∃ A : Subgroup K, (A.map K.subtype).Normal ∧ IsCyclic A ∧
      Nat.clog 2 A.index ≤ 2^12 * (d + 2 + Nat.clog 2 (finrank F U + 1))^3 := by
  obtain ⟨A,E,h⟩ := RelativeCore.exists_for K
  exact ⟨A,h.base,h.cyclic hg hf hs ha h1⟩

end GI.Quartic
