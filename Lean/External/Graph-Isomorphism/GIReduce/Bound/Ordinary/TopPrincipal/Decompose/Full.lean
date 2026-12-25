module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Relative
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Inner

@[expose] public section

/-!
# Full images have a natural module

If the multiplicity representation is surjective then any nonzero
intertwiner is an equivalence. Rank one operators give injectivity
and surjectivity separately.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module
open scoped TensorProduct

variable {F T U : Type} [Field F] [AddCommGroup T] [Module F T]
    [AddCommGroup U] [Module F U] (φ : End F T →ₐ[F] End F U)

theorem full_inner [Module.Finite F T] [Nontrivial U] (hp : Function.Surjective φ) :
    ∃ e : T ≃ₗ[F] U, ∀ A, φ A = LinearEquiv.conjAlgEquiv F e A := by
  obtain ⟨m,x,hx⟩ : ∃ (m : multiplicity φ) (x : T), m.val x ≠ 0 := by
    by_contra! hn
    have h : (1 : End F U) = 0 := on_columns φ fun m t => by
      rw [one_apply_eq_self,LinearMap.zero_apply,hn]
    exact one_ne_zero h
  have hi : Function.Injective m.val := by
    apply (injective_iff_map_eq_zero m.val).mpr
    intro t ht
    by_contra ht'
    obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one F ht'
    have h := intertwine φ m (d.smulRight x) t
    rw [LinearMap.smulRight_apply,hd,one_smul,ht,map_zero] at h
    exact hx h
  have hs : Function.Surjective m.val := by
    intro y
    obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one F hx
    obtain ⟨A,hA⟩ := hp (d.smulRight y)
    refine ⟨A x,?_⟩
    rw [intertwine,hA,LinearMap.smulRight_apply,hd,one_smul]
  let e := LinearEquiv.ofBijective m.val ⟨hi,hs⟩
  refine ⟨e,fun A => LinearMap.ext fun u => ?_⟩
  obtain ⟨t,rfl⟩ := e.surjective u
  change φ A (m.val t) = e (A (e.symm (e t)))
  rw [e.symm_apply_apply,← intertwine]
  rfl

end GI.Vector.Coordinates.Decompose
