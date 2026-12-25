module

public import GITheory.Group.Orthogonal.Coordinates

@[expose] public section

/-!
# Conjugating the full and derived quadratic isometry groups

An isometric change of coordinates carries the entire commutator
subgroup onto the commutator subgroup in the new coordinates. Its
action on vectors in either direction is explicit. Splitting off a
hyperbolic plane also preserves nondegeneracy of the polar form.
-/

namespace GI.Orthogonal

open QuadraticMap

variable {F U V : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V]

section

variable (e : U ≃ₗ[F] V) {B : U → F} {Q : V → F} (he : ∀ x, Q (e x) = B x)

include he in
theorem transport_group : (group B).map (transport e).toMonoidHom = group Q := by
  ext g
  rw [Subgroup.mem_map_equiv,mem_group,mem_group]
  have hh (x : U) :
      B ((transport e).symm g x) = Q (g (e x)) := by
    rw [← he]
    exact congrArg Q (e.apply_symm_apply _)
  constructor
  · intro h v
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [← hh,h,he]
  intro h x
  rw [hh,h,he]

include he in
theorem transport_derived :
    (⁅group B,group B⁆).map (transport e).toMonoidHom = ⁅group Q,group Q⁆ := by
  rw [Subgroup.map_commutator,transport_group e he]

/-- Restriction of the coordinate conjugation to the derived group. -/
def derivedEquiv (he : ∀ x, Q (e x) = B x) :
    ↥(⁅group B,group B⁆) ≃* ↥(⁅group Q,group Q⁆) :=
  ((transport e).subgroupMap _).trans (MulEquiv.subgroupCongr (transport_derived e he))

theorem derivedEquiv_apply (g : ↥(⁅group B,group B⁆)) (x : U) :
    (derivedEquiv e he g).val (e x) = e (g.val x) := by
  change e (g.val (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem derivedEquiv_symm_apply (g : ↥(⁅group Q,group Q⁆)) (x : U) :
    e (((derivedEquiv e he).symm g).val x) = g.val (e x) := by
  rw [← derivedEquiv_apply e he,(derivedEquiv e he).apply_symm_apply]

end

theorem Plane.nondegenerate {Q : QuadraticForm F V} (P : Plane Q)
    (hd : Q.polarBilin.Nondegenerate) : P.tail.polarBilin.Nondegenerate := by
  have h (x : P.rest) (hx : ∀ y, P.tail.polarBilin x y = 0) : x = 0 := by
    apply Subtype.ext
    apply hd.1
    intro y
    obtain ⟨y,rfl⟩ := P.coords.surjective y
    obtain ⟨hu,hv⟩ := (P.mem_rest _).mp x.property
    change polar Q x.val (y.1.1 • P.u + y.1.2 • P.v + y.2.val) = 0
    rw [polar_add_right,polar_add_right,polar_smul_right,polar_smul_right,
      polar_comm Q _ P.u,polar_comm Q _ P.v,hu,hv,smul_zero,smul_zero,zero_add,zero_add]
    exact hx y.2
  refine ⟨h,fun x hx => h x (fun y => ?_)⟩
  rw [polarBilin_apply_apply,polar_comm]
  exact hx y

end GI.Orthogonal
