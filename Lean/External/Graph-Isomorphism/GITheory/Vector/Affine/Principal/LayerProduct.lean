module

public import GITheory.Vector.Affine.Principal.LayerDegree

@[expose] public section

/-!
# Commuting families of active layers

Pointwise commutation of two subgroup images extends to their operator
algebras over E. The product of the relative dimensions of any pairwise
commuting family of central simple factors is at most the square of the
original prime-field dimension.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

variable (he : IsField (ρ.intertwiners ⊤))

theorem centralizes_layer (J : Subgroup G) (T : End F V)
    (he : ∀ x ∈ ρ.intertwiners ⊤, x*T = T*x)
    (hg : ∀ g ∈ J, ρ.act g * T = T * ρ.act g) : ∀ W ∈ ρ.layerAlgebra J, W*T = T*W := by
  have hle : ρ.layerAlgebra J ≤ Subalgebra.centralizer F {T} := by
    apply Algebra.adjoin_le
    intro W hw
    apply (Subalgebra.mem_centralizer_iff _).mpr
    intro Y hy
    rw [Set.mem_singleton_iff.mp hy]
    rcases hw with hw | ⟨g,rfl⟩
    · exact (he W hw).symm
    · exact (hg _ g.property).symm
  exact fun W hw => ((Subalgebra.mem_centralizer_iff _).mp (hle hw) T rfl).symm

include he in
theorem layers_commute (J K : Subgroup G)
    (h : ∀ g ∈ J, ∀ k ∈ K, ρ.act g * ρ.act k = ρ.act k * ρ.act g)
    (x : ρ.layerAlgebra J) (y : ρ.layerAlgebra K) : x.val * y.val = y.val * x.val := by
  refine ρ.centralizes_layer J y.val (fun z hz => ?_) (fun g hg => ?_) _ x.property
  · exact (((ρ.layer_center_iff _ _).mp (ρ.layer_center_contains K he hz)).2 _ y.property).symm
  · exact (ρ.centralizes_layer K (ρ.act g)
      (fun z hz => ((ρ.intertwines_iff _ _).mp hz g (Subgroup.mem_top _)).symm)
      (fun k hk => (h g hg k hk).symm) _ y.property).symm

include he in
theorem layer_product [Finite V] [Nontrivial V] {ι : Type*} (J : ι → Subgroup G)
    (hs : ∀ i, IsSimpleRing (ρ.layerAlgebra (J i)))
    (hc : ∀ i, ρ.layerCenter (J i) = ρ.intertwiners ⊤)
    (hm : ∀ i j, i ≠ j → ∀ g ∈ J i, ∀ k ∈ J j, ρ.act g * ρ.act k = ρ.act k * ρ.act g)
    (s : Finset ι) : (∏ i ∈ s, ρ.slotDegree (J i)) ≤ finrank F V ^ 2 := by
  let _ := he.toField
  let E := ρ.intertwiners ⊤
  let _ : ∀ H : Subgroup G, Algebra E (ρ.layerAlgebra H) := fun H => ρ.overField H he
  have : Finite (End F V) := Finite.of_injective (fun T : End F V => (T : V → V))
    LinearMap.coe_injective
  have : ∀ i, Algebra.IsCentral E (ρ.layerAlgebra (J i)) :=
    fun i => ρ.overField_central (J i) he (hc i)
  let f (i : ι) : ρ.layerAlgebra (J i) →ₐ[E] ρ.layerAlgebra ⊤ := {
    (Subalgebra.inclusion (ρ.layer_le (le_top : J i ≤ ⊤))).toRingHom with
    commutes' := fun _ => rfl }
  have h := GI.Vector.Affine.Slots.product_bound E (fun i => ρ.layerAlgebra (J i))
    s (fun i _ => f i) (fun i _ j _ hij x y =>
      Subtype.ext (ρ.layers_commute he (J i) (J j) (hm i j hij) x y))
  refine le_trans ?_ (ρ.slotDegree_le ⊤)
  simp only [fun H => ρ.slotDegree_eq H he]
  exact h

end GI.FiniteAlgebra.LinearRight
