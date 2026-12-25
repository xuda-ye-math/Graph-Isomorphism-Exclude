module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Model

@[expose] public section

/-!
# Irreducibility of an orthogonal space in dimension at least three

Split off a hyperbolic plane. The polar form stays nondegenerate
on the complement, so the two-shear argument in split coordinates
applies over every finite field.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z}

namespace Levi

theorem radical (hr : R.polarBilin.Nondegenerate) : R.radical = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  exact hr.1 x fun y => LinearMap.congr_fun hx.2 y

theorem tail_nondeg (P : Plane R) (hr : R.polarBilin.Nondegenerate) :
    P.tail.polarBilin.Nondegenerate := by
  have hl : P.tail.polarBilin.SeparatingLeft := by
    intro z hz
    apply Subtype.ext
    apply hr.1 z.val
    intro y
    obtain ⟨w,rfl⟩ := P.coords.surjective y
    obtain ⟨hu,hv⟩ := (P.mem_rest _).mp z.property
    change polar R z.val (w.1.1 • P.u + w.1.2 • P.v + w.2.val) = 0
    rw [polar_add_right, polar_add_right, polar_smul_right, polar_smul_right,
      polar_comm R z.val P.u, polar_comm R z.val P.v, hu, hv, smul_zero,
      smul_zero, zero_add, zero_add]
    exact hz w.2
  refine ⟨hl,fun x hx => hl x (fun y => ?_)⟩
  rw [polarBilin_apply_apply, polar_comm]
  exact hx y

theorem tail_nontrivial [Finite Z] (P : Plane R) (hd : 3 ≤ Module.finrank F Z) :
    Nontrivial P.rest := by
  let _ := Module.Finite.of_finite (R := F) (M := P.rest)
  have hp := P.dimension
  exact Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank F P.rest)

theorem transport_mem (P : Plane R) {g : Model F P.rest ≃ₗ[F] Model F P.rest}
    (hg : g ∈ group (form P.tail)) : transport P.coords g ∈ group R := by
  apply (mem_group _ _).mpr
  intro y
  obtain ⟨x,rfl⟩ := P.coords.surjective y
  change R (P.coords (g (P.coords.symm (P.coords x)))) = _
  rw [P.coords.symm_apply_apply, P.value, P.value]
  exact (mem_group _ _).mp hg x

end Levi

theorem irreducible [Finite F] [Finite Z] (R : QuadraticForm F Z)
    (hr : R.polarBilin.Nondegenerate) (hd : 3 ≤ Module.finrank F Z) (W : Submodule F Z)
    (hw : ∀ g : Z ≃ₗ[F] Z, g ∈ group R → ∀ x ∈ W, g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  obtain ⟨P⟩ := plane (Levi.radical hr) hd
  let _ := Levi.tail_nontrivial P hd
  let M := W.comap P.coords.toLinearMap
  have hs (g : Model F P.rest ≃ₗ[F] Model F P.rest)
      (hg : g ∈ group (form P.tail)) (x : Model F P.rest) (hx : x ∈ M) : g x ∈ M := by
    have h := hw _ (Levi.transport_mem P hg) (P.coords x) hx
    change P.coords (g (P.coords.symm (P.coords x))) ∈ W at h
    rwa [P.coords.symm_apply_apply] at h
  rcases Levi.model_irreducible P.tail (Levi.tail_nondeg P hr) M hs with h|h
  · left
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := P.coords.surjective y
    have he := (Submodule.eq_bot_iff _).mp h x hy
    rw [he,map_zero]
  right
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := P.coords.surjective y
  exact (show x ∈ M by rw [h]; exact Submodule.mem_top)

end GI.Height.OuterBudget.Quad
