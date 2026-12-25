module

public import GITheory.Group.Height.Outer.PSp.Geometry.Characteristic
public import GITheory.Group.Height.Outer.PSp.Recognize.Incidence

@[expose] public section

/-!
# A small conjugacy class lifting a projected transvection image

Every conjugate of the canonical lift projects to the automorphic image
of a transvection with the original coefficient. Its direction is a
nonzero vector. Choosing one such vector for each conjugate gives an
injection by uniqueness of the lift.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic

variable {F E T : Type*} [Field F] [Field E] [Algebra F E] [Group T] {ℓ : E →ₗ[F] F}

theorem conjugate_direction (p : Sp ℓ →* T) (hp : Function.Surjective p)
    (a : MulAut T) {v : E × E} {c : F} (hv : v ≠ 0) {g x : Sp ℓ}
    (hg : p g = a (p (scaled ℓ v c))) (hx : IsConj g x) :
    ∃ w : E × E, w ≠ 0 ∧ p x = a (p (scaled ℓ w c)) := by
  obtain ⟨y,rfl⟩ := isConj_iff.mp hx
  obtain ⟨k,hk⟩ := hp (a.symm (p y))
  refine ⟨k.val v, (map_ne_zero_iff _ k.val.injective).mpr hv,?_⟩
  rw [← scaled_conjugate,map_mul,map_mul,map_inv,hg,map_mul,map_mul,map_inv,
    map_mul,map_mul,map_inv,hk,a.apply_symm_apply]

theorem small_lift [Finite F] [Finite E] [Module.Finite F E]
    (hℓ : ℓ 1 = 1) (p : Sp ℓ →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (Sp ℓ)) (a : MulAut T)
    (v : E × E) (c : F) (hne : p (scaled ℓ v c) ≠ 1) :
    ∃ g : Sp ℓ, p g = a (p (scaled ℓ v c)) ∧ g ≠ 1 ∧ g ^ ringChar F = 1 ∧
      Recognize.count g ⊥ < Nat.card F ^ (2 * Module.finrank F E) := by
  have hv : v ≠ 0 := by
    intro he
    have hz : scaled ℓ v c = 1 := by
      apply Symplectic.ext
      intro x
      rw [scaled_apply,he,smul_zero,add_zero]
      rfl
    exact hne (by rw [hz,map_one])
  have ha : a (p (scaled ℓ v c)) ^ ringChar F = 1 := by
    rw [← map_pow,← map_pow,scaled_char,map_one,map_one]
  obtain ⟨g,hg,hp'⟩ := exists_char_lift hℓ p hk hp ha
  refine ⟨g,hg,fun he => hne (a.map_eq_one_iff.mp (by rw [← hg,he,map_one])),hp',?_⟩
  let C := {x : Sp ℓ // IsConj g x}
  have hc (x : C) : x.val ^ ringChar F = 1 := by
    obtain ⟨y,hy⟩ := isConj_iff.mp x.property
    change y * g * y⁻¹ = x.val at hy
    rw [← hy,← MulAut.conj_apply,← map_pow,hp',map_one]
  choose w hw he using fun x : C => conjugate_direction p hp a hv hg x.property
  have hi : Function.Injective w := by
    intro x y hxy
    exact Subtype.ext (char_lift_eq hℓ p hk (hc x) (hc y) (by rw [he,he,hxy]))
  have hs : Set.range w ⊂ Set.univ :=
    ⟨Set.subset_univ _,fun h => by
      obtain ⟨x,hx⟩ := h (Set.mem_univ (0 : E × E))
      exact hw x hx⟩
  have ht := Set.ncard_lt_ncard hs
  rw [Set.ncard_range_of_injective hi,Set.ncard_univ,
    Module.natCard_eq_pow_finrank (K := F) (V := E × E),Module.finrank_prod,← two_mul] at ht
  rwa [Recognize.count_zero]

end GI.Height.OuterBudget.Symp
