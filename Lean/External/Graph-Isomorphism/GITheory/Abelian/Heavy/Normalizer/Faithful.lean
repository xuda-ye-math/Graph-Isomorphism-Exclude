module

public import GITheory.Abelian.Heavy.Normalizer.Irreducible
public import GITheory.Abelian.Heavy.Dual.Bound

@[expose] public section

/-!
# Transport to any faithful irreducible representation

All three estimates are intrinsic to the group and its normal
subgroups. The representation in this file may be given by an
injective homomorphism on an abstract finite group.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Height GI.Linear Subgroup
open scoped GI.Linear

variable {K L : Type} [Group K] [Group L]

theorem centralizer_map (e : K ≃* L) (N : Subgroup K) :
    (centralizer (N : Set K)).map e.toMonoidHom =
      centralizer ((N.map e.toMonoidHom) : Set L) := by
  refine le_antisymm (map_centralizer_le_centralizer_image _ _) ?_
  intro x hx
  obtain ⟨z,rfl⟩ := e.surjective x
  refine ⟨z,mem_centralizer_iff.mpr ?_,rfl⟩
  intro y hy
  apply e.injective
  rw [map_mul,map_mul]
  exact mem_centralizer_iff.mp hx _ (mem_map_of_mem _ hy)

variable [Finite K] {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Finite V] {σ : K →* (V ≃ₗ[F] V)} {c w : ℕ}

theorem faithful_outer (bound : Simple.OuterOrder.{0} c)
    (hf : Function.Injective σ) (hi : Irreducible σ) (hw : Nat.card V ≤ 2^w)
    (N : Subgroup K) [hn : N.Normal] :
    mass (K ⧸ envelope N) ≤ (289+4*c)*w := by
  let e := MonoidHom.ofInjective hf
  have := hn.map e.toMonoidHom e.surjective
  have he : (envelope N).map e.toMonoidHom = envelope (N.map e.toMonoidHom) := by
    rw [envelope,Subgroup.map_sup,centralizer_map]
  rw [mass.congr (QuotientGroup.congr _ _ e he)]
  exact outer bound hi.range hw _

omit [Finite K] in
theorem faithful_dual (hf : Function.Injective σ) (hi : Irreducible σ)
    (N : Subgroup K) [hn : N.Normal] (hl : Nat.card V < Nat.card N) :
    Nat.card (centralizer (N : Set K)) < Nat.card V := by
  let e := MonoidHom.ofInjective hf
  have := hn.map e.toMonoidHom e.surjective
  rw [← card_map_of_injective (f := e.toMonoidHom) e.injective,centralizer_map]
  apply dual_strict hi.range
  rwa [card_map_of_injective (f := e.toMonoidHom) e.injective]

theorem faithful_abelian (bound : Simple.OuterOrder.{0} c)
    (hf : Function.Injective σ) (hi : Irreducible σ) (hw : Nat.card V ≤ 2^w) :
    abelianOrder K ≤ 2^((17+2*c)*w) := by
  rw [abelianOrder.of_injective σ hf,mul_comm _ w,pow_mul]
  exact (abelian_order bound hi.range).trans (Nat.pow_le_pow_left hw _)

end GI.Abelian.Heavy.Normalizer
