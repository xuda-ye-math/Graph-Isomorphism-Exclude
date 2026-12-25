module

public import GITheory.Vector.Homogeneous.Quartic.Scalar.Field

@[expose] public section

/-!
# Conjugation and the class-two contribution

Pass to the faithful linear image to apply the scalar index and layer
estimates. Full centralizers are unchanged by this identification.
-/

namespace GI.Quartic

open Module Subgroup GI.FiniteAlgebra.Solvable

variable {K F U : Type} [Group K] [Field F] [AddCommGroup U] [Module F U]
    (σ : K →* (U ≃ₗ[F] U)) (hf : Function.Injective σ) (A : Subgroup K)

namespace Scalar

include hf in
theorem centralizer_eq :
    commuteWith σ.rangeRestrict A = centralizer (A : Set K) := by
  ext g
  rw [commuteWith_iff,mem_centralizer_iff]
  constructor
  · intro h x hx
    apply hf
    rw [map_mul,map_mul]
    exact congrArg (fun z : σ.range => z.val) (h x hx)
  · intro h x hx
    rw [← map_mul, ← map_mul, h x hx]

theorem contains (x : σ.range) (hx : x ∈ A.map σ.rangeRestrict) :
    GI.Linear.op σ.range x ∈ algebra σ A := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact mem σ A hy

include hf in
theorem layer (E : Subgroup K) (hle : A ≤ E) (hc : A ≤ centralizer (E : Set K))
    (hb : ⁅E,E⁆ ≤ A) (hx : E ⊓ centralizer (E : Set K) ≤ A) :
    Layer σ.rangeRestrict A E := by
  refine ⟨hle, ?_, ?_, ?_⟩
  · rw [centralizer_eq σ hf]
    exact hc
  · rw [← Subgroup.map_commutator]
    exact Subgroup.map_mono hb
  · rw [centralizer_eq σ hf]
    exact hx

theorem finite [Finite U] [Nontrivial U]
    (h : ∀ f ∈ algebra σ A, f ≠ 0 → Function.Injective f) :
    Finite (algebra σ A) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : U)
  apply Finite.of_injective (fun f : algebra σ A => f.val v)
  intro b c he
  by_contra hn
  have hi := h _ ((algebra σ A).sub_mem b.property c.property)
    (sub_ne_zero.mpr (fun e => hn (Subtype.ext e)))
  exact hv (hi ((sub_eq_zero.mpr he).trans (map_zero _).symm))

end Scalar

variable [Nontrivial U] [Finite U] [IsMulCommutative A]
    (h : ∀ f ∈ Algebra.adjoin F ((fun x => (σ x).toLinearMap) '' (A : Set K)),
      f ≠ 0 → Function.Injective f)

include hf h

theorem scalar_index_le [A.Normal] :
    (centralizer (A : Set K)).index ≤ finrank F U := by
  have : Finite (Scalar.algebra σ A) := Scalar.finite σ A h
  have : IsDomain (Scalar.algebra σ A) := Scalar.domain σ A h
  have ha : A ≤ centralizer (A : Set K) := le_centralizer_iff_isMulCommutative.mpr ‹_›
  rw [← Scalar.centralizer_eq σ hf] at ha ⊢
  exact initial_index (Scalar.contains σ A) σ.rangeRestrict_surjective ha

theorem scalar_index [A.Normal] :
    (centralizer (A : Set K)).index ≤ (finrank F U)^2 :=
  (scalar_index_le σ hf A h).trans (Nat.le_self_pow (by decide) _)

theorem scalar_layer (E : Subgroup K) (hle : A ≤ E) (hc : A ≤ centralizer (E : Set K))
    (hb : ⁅E,E⁆ ≤ A) (hx : E ⊓ centralizer (E : Set K) ≤ A) :
    A.relIndex E ≤ (finrank F U)^2 := by
  have : Finite (Scalar.algebra σ A) := Scalar.finite σ A h
  have : IsDomain (Scalar.algebra σ A) := Scalar.domain σ A h
  exact (Scalar.layer σ hf A E hle hc hb hx).degree (Scalar.contains σ A)

theorem scalar_layer_card (E : Subgroup K) (hle : A ≤ E)
    (hc : A ≤ centralizer (E : Set K)) (hb : ⁅E,E⁆ ≤ A)
    (hx : E ⊓ centralizer (E : Set K) ≤ A) :
    Nat.card (E ⧸ A.subgroupOf E) ≤ (finrank F U)^2 :=
  scalar_layer σ hf A h E hle hc hb hx

end GI.Quartic
