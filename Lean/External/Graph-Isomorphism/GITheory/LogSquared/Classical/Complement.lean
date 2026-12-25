module

public import GITheory.LogSquared.Classical.CharacterAction
public import GITheory.LogSquared.Classical.TensorQuotient

@[expose] public section

/-!
# Descent from the full module, including character projection

The output is a surjection from the original space. The choice of
a nonzero isotypic space is justified by a moved central element.
-/

namespace GI.LogSquared.Classical.Twist.Data.Parameters
open Module Multiplicative TensorProduct

universe u v w
variable {H L U Z : Type*} {K : Type u} {X : Type v} [Group H] [Group L] [AddCommGroup U] [AddCommGroup Z]
    [Field K] [IsAlgClosed K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [Fintype Z] [Fintype U] {κ : L →* H}
    (P : Parameters κ U Z) (ρ : H →* (X ≃ₗ[K] X))

omit [Fintype U] in
theorem active [Group.IsPerfect H] {S : Type*} [Group S] [IsSimpleGroup S]
    (f : H →* S) (hf : Function.Surjective f) (hk : f.ker ≤ Subgroup.center H)
    (hz : f (P.center P.test) ≠ 1) (hr : ρ ≠ 1) (hc : (Nat.card Z : K) ≠ 0) :
    ∃ χ : Multiplicative Z →* Kˣ, χ P.test ≠ 1 ∧ P.space ρ χ ≠ ⊥ :=
  choose_central (ρ.comp P.center) hc P.test (moved_of_simple f hf hk ρ hr _ hz)

theorem quotient {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Nontrivial V] (χ : Multiplicative Z →* Kˣ) (hχ : χ P.test ≠ 1)
    (hn : P.space ρ χ ≠ ⊥) (hc : (Nat.card Z : K) ≠ 0) (hu : (Fintype.card U : K) ≠ 0)
    (A : U → (V ≃ₗ[K] V)) (ha : (P.data χ hχ).Acts A) (hs : Simple A)
    (β : L →* (V ≃ₗ[K] V)) (hb : ∀ l, Implements A (P.shift l) (β l)) :
    ∃ (Y : Type (max v w)) (_ : AddCommGroup Y) (_ : Module K Y) (_ : FiniteDimensional K Y)
      (τ : L →* (Y ≃ₗ[K] Y)) (T : X →ₗ[K] V ⊗[K] Y),
      Nontrivial Y ∧ Simple (fun g => τ g) ∧ Function.Surjective T ∧
      (∀ l x, T (ρ (κ l) x) = TensorProduct.congr (β l) (τ l) (T x)) ∧
      finrank K V * finrank K Y ≤ finrank K X := by
  have : Nontrivial (P.space ρ χ) := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨S,τ,T,ht,hi,ho,he,hd⟩ := (P.data χ hχ).descend A (P.operators ρ χ) ha hs hu
    (P.operators_act ρ χ hχ) β (P.complement ρ χ) P.shift hb (P.complement_implements ρ χ)
  let C := centralMap (ρ.comp P.center) χ
  refine ⟨_,_,_,inferInstance,τ,T.comp C,ht,hi,ho.comp (central_onto _ _ hc),?_,
    hd.trans (P.space ρ χ).finrank_le⟩
  intro l x
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  exact (congrArg T (P.project_equivariant ρ χ l x)).trans (he l (C x))

end GI.LogSquared.Classical.Twist.Data.Parameters
