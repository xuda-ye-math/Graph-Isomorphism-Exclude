module

public import GITheory.Group.Affine.Irreducible

@[expose] public section

/-!
# Exact reduction of the affine abelian product to an irreducible image

The translation group has order equal to the permutation degree and
is the kernel of the linear representation. The product of the abelian
composition factor orders of the original group is exactly the degree
times the corresponding product for the linear image.
-/

namespace GI

universe u

namespace Linear

scoped instance finiteEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Finite (V ≃ₗ[K] V) :=
  Finite.of_injective (fun f : V ≃ₗ[K] V => (f : V → V))
    (fun _ _ he => LinearEquiv.ext (congrFun he))

def AbelianBound (c : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type u) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (H : Subgroup (V ≃ₗ[ZMod p] V)), Irreducible H.subtype →
      abelianOrder H ≤ (Nat.card V)^c

end Linear

namespace RightAction.Primitive

open scoped IsMulCommutative Linear

variable {G : Type u} {X : Type*} [Group G] [Finite G] {M : Subgroup G} [M.Normal]
    [IsMulCommutative M] {ρ : RightAction G X} (h : ρ.Primitive)
    (hf : Function.Injective ρ.toPerm) (hne : M ≠ ⊥)

include h hf hne

theorem affine_formula (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive M)] :
    (Affine.representation M p).ker = M ∧
      abelianOrder G = Nat.card X * abelianOrder (Affine.representation M p).range := by
  have hk := (Affine.representation_kernel M p).trans (h.abelian_centralizer hf hne)
  refine ⟨hk,?_⟩
  rw [abelianOrder.kernel (Affine.representation M p),hk,abelianOrder.of_solvable M,
    h.abelian_card hf hne]

theorem affine_image :
    ∃ (p : ℕ) (_ : Fact p.Prime) (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod p) V)
      (_ : Finite V) (σ : G →* (V ≃ₗ[ZMod p] V)),
      σ.ker = M ∧ Linear.Irreducible σ ∧ Nat.card V = Nat.card X ∧
      abelianOrder G = Nat.card X * abelianOrder σ.range := by
  have hm := h.abelian_minimal hf hne
  obtain ⟨p,hp,he⟩ := hm.prime_exponent
  have : Fact p.Prime := ⟨hp⟩
  let hmod : Module (ZMod p) (Additive M) := AddCommGroup.zmodModule (by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul,he]; rfl)
  have hformula := h.affine_formula hf hne p
  exact ⟨p,inferInstance,Additive M,inferInstance,hmod,inferInstance,Affine.representation M p,
    hformula.1,Affine.irreducible M p hm,(Nat.card_congr Additive.toMul).trans
      (h.abelian_card hf hne),hformula.2⟩

theorem affine_product {c : ℕ} (bound : Linear.AbelianBound.{u} c) :
    abelianOrder G ≤ (Nat.card X)^(c+1) := by
  obtain ⟨p,_,V,_,_,_,σ,_,hi,hcard,he⟩ := h.affine_image hf hne
  rw [he,pow_succ',← hcard]
  exact Nat.mul_le_mul_left _ (bound p V σ.range hi.range)

end RightAction.Primitive
end GI
