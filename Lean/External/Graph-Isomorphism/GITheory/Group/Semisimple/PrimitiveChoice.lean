module

public import GITheory.Group.Semisimple.Choice
public import GITheory.Group.Linear.Primitive

@[expose] public section

/-!
# A dichotomy for primitive linear groups

For a primitive linear group in GammaHat(d), either the abelian
composition factors have polynomial product or the full group has
order at most the size of the module times the small-group budget.
-/

namespace GI.Linear

open scoped GI.Linear
open Subgroup

universe u

variable {K : Type} {V : Type u} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [Finite V] {H : Subgroup (V ≃ₗ[K] V)}

theorem Primitive.choice {d M c : ℕ} (hp : Primitive H)
    (bound : Simple.ComponentBound.{u} d M c) (hg : GammaHat d H) :
    4 * abelianOrder H ≤ Nat.card V^(13 + 3*c) ∨ Nat.card H ≤ Nat.card V * M^c := by
  obtain ⟨A,E,hA,_,_,h⟩ := Core.exists_for H
  let C := centralizer (E : Set H)
  let N := A.subgroupOf C
  let p := QuotientGroup.mk' N
  let σ := H.subtype.comp C.subtype
  have hz : p.ker ≤ center C := by
    rw [QuotientGroup.ker_mk']
    intro a ha
    apply mem_center_iff.mpr
    intro x
    exact Subtype.ext (mem_centralizer_iff.mp x.property _ (h.le ha)).symm
  have ho := QuotientGroup.mk'_surjective N
  have hmove : ∀ g : H, ∃ (u : MulAut C) (e : MulAut (C ⧸ N)),
      (∀ x, p (u x) = e (p x)) ∧ (∀ x, g.val * σ x * g.val⁻¹ = σ (u x)) := by
    intro g
    let u : MulAut C := MulAut.conjNormal g
    have he : N.map u.toMonoidHom = N := by
      ext x
      rw [mem_map_equiv]
      constructor
      · intro hx
        have hn : u (u.symm x) ∈ N := hA.conj_mem _ hx g
        rwa [MulEquiv.apply_symm_apply] at hn
      intro hx
      exact hA.conj_mem _ hx g⁻¹
    exact ⟨u,QuotientGroup.congr N N u he,fun _ => rfl,fun _ => rfl⟩
  have hq := h.radicalFree.linear_choice bound (GammaHat.of_surjective p ho
    (hg.subgroup C)) hp p ho hz σ (H.subtype_injective.comp C.subtype_injective) hmove
  apply hq.imp_left
  intro ha
  rw [show 13+3*c=13+(c+2*c) by omega,pow_add]
  exact (h.cost_with_factor hp).trans (Nat.mul_le_mul_left _ ha)

end GI.Linear
