module

public import GITheory.Vector.Affine.Principal.LayerProduct

@[expose] public section

/-!
# Telescoping the degree over a chain of centralizers

An active layer uses a factor equal to its algebra degree. The remaining
normal subgroup maps to the centralizer in the current algebra. Thus the
products from distinct steps telescope, without storing earlier factors.
-/

namespace GI.Vector.Affine.Slots

open Module

theorem pair_bound {F A B C : Type*} [Field F] [Ring A] [Ring B] [Ring C]
    [Algebra F A] [Algebra F B] [Algebra F C]
    [IsSimpleRing A] [Algebra.IsCentral F A] [Module.Finite F A] [Module.Finite F B]
    (f : A →ₐ[F] B) (u : C →ₐ[F] B) (hu : Function.Injective u)
    (h : ∀ x y, f x * u y = u y * f x) :
    finrank F A * finrank F C ≤ finrank F B := by
  let T := Subalgebra.centralizer F (Set.range f)
  let t := u.codRestrict T (by
    intro y
    apply (Subalgebra.mem_centralizer_iff F).mpr
    rintro _ ⟨x,rfl⟩
    exact h x y)
  have hi : Function.Injective t.toLinearMap :=
    fun _ _ he => hu (congrArg (fun x : T => x.val) he)
  exact (Nat.mul_le_mul_left _ (LinearMap.finrank_le_finrank_of_injective hi)).trans
    (centralizer_bound f)

end GI.Vector.Affine.Slots

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

variable (he : IsField (ρ.intertwiners ⊤)) [Finite V] [Nontrivial V]

include he in
theorem slotDegree_pos (J : Subgroup G) : 0 < ρ.slotDegree J := by
  let _ := he.toField
  let _ := ρ.overField J he
  have : Finite (End F V) := Finite.of_injective (fun T : End F V => (T : V → V))
    LinearMap.coe_injective
  rw [ρ.slotDegree_eq J he]
  exact finrank_pos

omit [Nontrivial V] in
include he in
theorem degree_drop {J K L : Subgroup G} (hj : J ≤ K) (hl : L ≤ K)
    [IsSimpleRing (ρ.layerAlgebra J)] (hc : ρ.layerCenter J = ρ.intertwiners ⊤)
    (hm : ∀ g ∈ J, ∀ k ∈ L, ρ.act g * ρ.act k = ρ.act k * ρ.act g) :
    ρ.slotDegree J * ρ.slotDegree L ≤ ρ.slotDegree K := by
  let _ := he.toField
  let E := ρ.intertwiners ⊤
  let _ : ∀ H : Subgroup G, Algebra E (ρ.layerAlgebra H) := fun H => ρ.overField H he
  have : Finite (End F V) := Finite.of_injective (fun T : End F V => (T : V → V))
    LinearMap.coe_injective
  have : Algebra.IsCentral E (ρ.layerAlgebra J) := ρ.overField_central J he hc
  let f : ρ.layerAlgebra J →ₐ[E] ρ.layerAlgebra K := {
    (Subalgebra.inclusion (ρ.layer_le hj)).toRingHom with commutes' := fun _ => rfl }
  let u : ρ.layerAlgebra L →ₐ[E] ρ.layerAlgebra K := {
    (Subalgebra.inclusion (ρ.layer_le hl)).toRingHom with commutes' := fun _ => rfl }
  simp only [fun H => ρ.slotDegree_eq H he]
  exact GI.Vector.Affine.Slots.pair_bound f u
    (fun _ _ h => Subtype.ext (congrArg (fun x : ρ.layerAlgebra K => x.val) h))
    (fun x y => Subtype.ext (ρ.layers_commute he J L hm x y))

include he in
theorem degree_product {ι : Type*} {K : Subgroup G} (J : ι → Subgroup G)
    (hl : ∀ i, J i ≤ K) (hs : ∀ i, IsSimpleRing (ρ.layerAlgebra (J i)))
    (hc : ∀ i, ρ.layerCenter (J i) = ρ.intertwiners ⊤)
    (hm : ∀ i j, i ≠ j → ∀ g ∈ J i, ∀ k ∈ J j, ρ.act g * ρ.act k = ρ.act k * ρ.act g)
    (s : Finset ι) : (∏ i ∈ s, ρ.slotDegree (J i)) ≤ ρ.slotDegree K := by
  let _ := he.toField
  let E := ρ.intertwiners ⊤
  let _ : ∀ H : Subgroup G, Algebra E (ρ.layerAlgebra H) := fun H => ρ.overField H he
  have : Finite (End F V) := Finite.of_injective (fun T : End F V => (T : V → V))
    LinearMap.coe_injective
  have : ∀ i, Algebra.IsCentral E (ρ.layerAlgebra (J i)) :=
    fun i => ρ.overField_central (J i) he (hc i)
  let f (i : ι) : ρ.layerAlgebra (J i) →ₐ[E] ρ.layerAlgebra K := {
    (Subalgebra.inclusion (ρ.layer_le (hl i))).toRingHom with commutes' := fun _ => rfl }
  simp only [fun H => ρ.slotDegree_eq H he]
  exact GI.Vector.Affine.Slots.product_bound E (fun i => ρ.layerAlgebra (J i))
    s (fun i _ => f i) (fun i _ j _ hij x y =>
      Subtype.ext (ρ.layers_commute he (J i) (J j) (hm i j hij) x y))

end GI.FiniteAlgebra.LinearRight
