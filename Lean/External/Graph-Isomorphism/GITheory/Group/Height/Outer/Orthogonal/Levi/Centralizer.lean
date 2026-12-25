module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Commuting
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Irreducible
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Membership

@[expose] public section

/-!
# Scalar centralizer of the derived orthogonal group

Split a second hyperbolic plane inside the complement. Its shears
belong to the derived group, by a torus commutator over a field of
order at least three, and by reflection commutators over the binary
field. The commuting calculation then applies in these coordinates.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z}

namespace Levi

theorem transport_derived (P : Plane R) {g : Model F P.rest ≃ₗ[F] Model F P.rest}
    (hg : g ∈ Omega P.tail) : transport P.coords g ∈ ⁅group R,group R⁆ := by
  let f := (transport P.coords).toMonoidHom
  have hm : (group (form P.tail)).map f ≤ group R := by
    rintro _ ⟨k,hk,rfl⟩
    exact transport_mem P hk
  have hd : (Omega P.tail).map f ≤ ⁅group R,group R⁆ := by
    rw [Omega, Subgroup.map_commutator]
    exact Subgroup.commutator_mono hm hm
  exact hd ⟨g,hg,rfl⟩

theorem tail_shear [Finite F] [Finite Z] (hr : Regular R) (P : Plane R) (x : P.rest) :
    shear P.tail x 1 ∈ Omega P.tail := by
  rcases hr.size with hf|hd
  · obtain ⟨c,hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    apply shear_derived P.tail x c _ 1
    intro he
    rw [show c = 1 from Units.ext he, orderOf_one, Nat.card_units] at hc
    omega
  have hp := tail_nondeg P hr.nondeg
  by_cases hx : P.tail x = 0
  · have hn := P.dimension
    obtain ⟨y,hy,hny⟩ := exists_anisotropic_perp hp (by omega) x
    have he : P.tail (x+y) ≠ 0 := by
      rwa [QuadraticMap.map_add P.tail, hx, hy, zero_add, add_zero]
    have hm := anisotropic_shift_mem hp he
    rw [shear_sum] at hm
    exact ((Omega P.tail).mul_mem_cancel_right (anisotropic_shift_mem hp hny)).mp hm
  exact anisotropic_shift_mem hp hx

end Levi

theorem Regular.centralizer [Finite F] [Finite Z] (hr : Regular R)
    (hd : 3 ≤ Module.finrank F Z) (g : Z ≃ₗ[F] Z)
    (hg : ∀ k : Z ≃ₗ[F] Z, k ∈ ⁅group R,group R⁆ → g * k = k * g) :
    ∃ c : F, c ≠ 0 ∧ ∀ v, g v = c • v := by
  obtain ⟨P⟩ := plane hr.radical hd
  let _ := Levi.tail_nontrivial P hd
  let b := (transport P.coords).symm g
  have hb (k) (hk : k ∈ Omega P.tail) : b * k = k * b := by
    apply (transport P.coords).injective
    rw [map_mul, map_mul, show transport P.coords b = g from
      (transport P.coords).apply_symm_apply g]
    exact hg _ (Levi.transport_derived P hk)
  obtain ⟨c,hc,he⟩ := Levi.commuting (Levi.tail_nondeg P hr.nondeg)
    (Levi.tail_shear hr P) b hb
  refine ⟨c,hc,fun v => ?_⟩
  obtain ⟨x,rfl⟩ := P.coords.surjective v
  have hw := congrArg P.coords (he x)
  change P.coords (P.coords.symm (g (P.coords x))) = P.coords (c • x) at hw
  rwa [P.coords.apply_symm_apply, map_smul] at hw

end GI.Height.OuterBudget.Quad
