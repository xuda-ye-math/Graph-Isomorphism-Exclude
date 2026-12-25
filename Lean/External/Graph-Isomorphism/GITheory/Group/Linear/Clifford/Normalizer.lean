module

public import GITheory.Group.Linear.Clifford.Family

@[expose] public section

/-!
# Order of a primitive linear group normalizing a large subgroup

The kernel of conjugation on the normalized subgroup lies in its
commuting ring. If the subgroup is larger than the representation
space, the kernel has order at most the size of that space.
-/

namespace GI.Linear.Clifford.Normalized

open Subgroup

variable {A K V : Type*} [Group A] [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} {σ : A →* (V ≃ₗ[K] V)}

theorem order [Finite V] (h : Normalized σ H) (hp : Primitive H)
    (hi : Function.Injective σ) (hl : Nat.card V < Nat.card σ.range) :
    Nat.card H ≤ Nat.card V * Nat.card (MulAut A) := by
  have : Finite (V ≃ₗ[K] V) := Finite.of_injective (fun g : V ≃ₗ[K] V => (g : V → V))
    (fun _ _ he => LinearEquiv.ext (congrFun he))
  let N := normalizer (σ.range : Set (V ≃ₗ[K] V))
  let p := σ.range.normalizerMonoidHom
  have hle : H ≤ N := by
    apply le_normalizer_iff.mpr
    rintro g hg _ ⟨a,rfl⟩
    obtain ⟨c,he⟩ := h ⟨g,hg⟩ a
    exact ⟨c,he.symm⟩
  have hk : Nat.card p.ker ≤ Nat.card V := by
    let τ := N.subtype.comp p.ker.subtype
    have ht : Function.Injective τ := N.subtype_injective.comp p.ker.subtype_injective
    rw [Nat.card_congr (MonoidHom.ofInjective ht).toEquiv]
    apply le_trans _ (h.small_centralizer hp hl)
    apply Family.card_le_end
    intro x a v
    have hx := (normalizerMonoidHom_ker σ.range).le x.property
    have hcomm : σ a * τ x = τ x * σ a := mem_centralizer_iff.mp
      (show τ x ∈ centralizer (σ.range : Set (V ≃ₗ[K] V)) from hx) (σ a) ⟨a,rfl⟩
    exact DFunLike.congr_fun hcomm.symm v
  have hr : Nat.card p.range ≤ Nat.card (MulAut A) :=
    p.range.card_le_card_group.trans
      (Nat.card_congr (MulAut.congr (MonoidHom.ofInjective hi)).toEquiv).symm.le
  refine (card_le_of_le hle).trans ?_
  rw [← p.ker.card_mul_index,index_ker]
  exact Nat.mul_le_mul hk hr

end GI.Linear.Clifford.Normalized
