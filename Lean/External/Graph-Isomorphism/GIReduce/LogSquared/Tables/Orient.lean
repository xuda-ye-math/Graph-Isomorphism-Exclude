module

public import GIReduce.LogSquared.Tables.Conjugate

@[expose] public section

/-!
# The two orientations of an invariant proper subspace
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}


open Module

variable (τ : RightAction SL(m,F) (Fin n)) (i : Fin n)
    (U V : Submodule F (Vectors F m)) (h : IsCompl U V)
    (hu : Invariant (τ.stabilizer i) U)

include h hu in
theorem large_side (c : Cut m) (hv : finrank F V = c.val) (hw : finrank F U = m-c.val) :
    ∃ z : Frame F m, Frame.fits τ i z := by
  let e := Frame.indices (show Frame F m from (c,false,1))
  obtain ⟨A,hA⟩ := adapted V U h.symm e hv hw
  let z : Frame F m := (c,false,A)
  refine ⟨z,?_⟩
  have hp : ∀ g ∈ (τ.comap z.change.toMonoidHom).stabilizer i, preserves g :=
    fun g hg => block_zero Sum.inl Sum.inr (by simp) e A hu (fun v => (hA v).2) g hg
  intro g hg
  exact ⟨hp g hg,hp _ (Subgroup.inv_mem _ hg)⟩

include h hu in
theorem small_side (c : Cut m) (hw : finrank F U = c.val) (hv : finrank F V = m-c.val) :
    ∃ z : Frame F m, Frame.fits τ i z := by
  let e := Frame.indices (show Frame F m from (c,true,1))
  obtain ⟨A,hA⟩ := adapted U V h e hw hv
  let z : Frame F m := (c,true,A)
  refine ⟨z,?_⟩
  intro g hg
  let x := opposite F z.left z.rest g
  have hx : basisChange e A x ∈ τ.stabilizer i := hg
  have hy : basisChange e A x⁻¹ ∈ τ.stabilizer i := by
    rw [map_inv]
    exact Subgroup.inv_mem _ hx
  have hp := block_zero Sum.inr Sum.inl (by simp) e A hu (fun v => (hA v).1)
  have hz := (opposite_iff x).mpr ⟨fun k j => hp _ hx j k,fun k j => hp _ hy j k⟩
  have he : opposite F z.left z.rest x = g := dual_twice g
  rwa [he] at hz

end GI.LogSquared.Star.Linear
