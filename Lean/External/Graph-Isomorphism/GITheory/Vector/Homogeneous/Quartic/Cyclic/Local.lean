module

public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Index
public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Socle
public import GITheory.Vector.Homogeneous.Quartic.Residual.Local

@[expose] public section

/-!
# Two homogeneity tests suffice

For any relative class-two core, it is enough to test the center and
one canonical subgroup of its centralizer. The latter is the derived
subgroup of the full preimage of the residual socle.
-/

namespace GI.Quartic

open GI.FiniteAlgebra GI.Abelian.Types Module Subgroup

variable {G F U : Type} [Group G] [Finite G] [Field F] [AddCommGroup U]
    [Module F U] [Finite U] [Nontrivial U] {K : Subgroup G} [K.Normal] {d : ℕ}
    {ρ : LinearRight F K U} {σ : K →* (U ≃ₗ[F] U)}

def residualTest {K : Type} [Group K] (A E : Subgroup K) [A.Normal] : Subgroup K :=
  let C := centralizer (E : Set K)
  (liftedSocle (QuotientGroup.mk' (A.subgroupOf C))).map C.subtype

namespace RelativeCore

variable {A E : Subgroup K} [A.Normal] (h : RelativeCore K A E)

include h

theorem test_normal : ((residualTest A E).map K.subtype).Normal := by
  have := h.stable
  let C := centralizer (E : Set K)
  have : (C.map K.subtype).Normal := ambient_centralizer
  exact Residual.normal K C _ (liftedSocle_characteristic _
    (QuotientGroup.mk'_surjective _) h.central_ker h.radicalFree)

theorem local_cyclic (hg : GammaHat d K) (hf : Function.Injective σ) (hs : ρ.Simple)
    (ha : ∀ g, ρ.act g = (σ g⁻¹).toLinearMap)
    (hA : Subsingleton (Index ρ A)) (hB : Subsingleton (Index ρ (residualTest A E))) :
    IsCyclic A ∧ Nat.clog 2 A.index ≤ 2^12 * (d + 2 + Nat.clog 2 (finrank F U + 1))^3 := by
  have := h.abelian
  have : E.Normal := Normal.of_map_subtype h.stable
  have hi := scalar_injective hs hA ha
  obtain ⟨R,_,_,φ,hφ⟩ := scalar_map σ hf A hi
  refine ⟨isCyclic_of_injective_ringHom φ hφ,?_⟩
  have hc := scalar_index_le σ hf A hi
  have hq := scalar_layer_card σ hf A hi E h.le h.central h.comm h.center
  have htwo := (class_two_index A E h.le h.central h.center φ hφ).trans
    (Nat.mul_le_mul_right _ hc)
  let C := centralizer (E : Set K)
  let Q := C ⧸ A.subgroupOf C
  let p := QuotientGroup.mk' (A.subgroupOf C)
  have ho : Function.Surjective p := QuotientGroup.mk'_surjective _
  have : (residualTest A E).Normal := Normal.of_map_subtype h.test_normal
  have hsub := faithful_submodule hs hB ha hf
  have hr : RadicalFree Q := h.radicalFree
  let _ := Fintype.ofFinite (RadicalFree.minima Q)
  obtain ⟨P⟩ := hr.powers
  obtain ⟨D⟩ := Classical.nonempty_pi.mpr fun i =>
    RadicalFree.exists_lift p ho (RadicalFree.component P i) (RadicalFree.component_injective P i)
  unfold residualTest at hsub
  dsimp only at hsub
  rw [liftedSocle_eq p P D h.central_ker] at hsub
  have hbound := residual_bound_for K C p h.central_ker P D σ hsub hf hr
    (GammaHat.of_surjective p ho (hg.subgroup C))
  apply cyclic_price_cubic hq
  rw [← relIndex_mul_index h.central]
  exact Nat.mul_le_mul hbound htwo

end RelativeCore

end GI.Quartic
