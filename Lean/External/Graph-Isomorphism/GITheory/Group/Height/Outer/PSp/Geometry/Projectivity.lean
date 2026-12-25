module

public import GITheory.Group.Height.Outer.PSp.Geometry.Addition
public import GITheory.Group.Height.Outer.PSp.Basis.Frame

@[expose] public section

/-!
# Semilinear representatives from transport of hyperplanes

A finite vector space of dimension at least three admits a semilinear
representative of any map transporting the zero sets of all linear forms.
The representative agrees with the given map up to a nonzero factor at
each vector. No bijection hypothesis on the original map is needed.
-/

namespace GI.Height.OuterBudget.Symp.Planes

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

def entrywise (σ : RingAut F) (ι : Type*) :
    (ι → F) ≃ₛₗ[(σ : F →+* F)] (ι → F) where
  toFun x := σ ∘ x
  invFun y := σ.symm ∘ y
  map_add' x y := funext (fun i => map_add σ (x i) (y i))
  map_smul' a x := funext (fun i => map_mul σ a (x i))
  left_inv x := funext (fun i => σ.symm_apply_apply (x i))
  right_inv y := funext (fun i => σ.apply_symm_apply (y i))

theorem semilinear [Finite F] [FiniteDimensional F V] {f : V → V}
    (h : Planes F f) (hd : 3 ≤ Module.finrank F V) :
    ∃ σ : RingAut F, ∃ g : V ≃ₛₗ[(σ : F →+* F)] V,
      ∀ x : V, ∃ a : F, a ≠ 0 ∧ f x = a • g x := by
  let B := Module.finBasis F V
  obtain ⟨C,hC⟩ := h.chart B
  obtain ⟨σ,r⟩ := hC.ratios (by rwa [Fintype.card_fin])
  let g : V ≃ₛₗ[(r.aut : F →+* F)] V :=
    B.equivFun.trans ((entrywise r.aut _).trans C.equivFun.symm)
  refine ⟨r.aut,g,fun x => ?_⟩
  obtain ⟨a,ha,he⟩ := r.scalar (B.equivFun x)
  change C.equivFun (f (B.equivFun.symm (B.equivFun x))) = _ at he
  rw [B.equivFun.symm_apply_apply] at he
  refine ⟨a,ha,C.equivFun.injective ?_⟩
  rw [map_smul]
  change C.equivFun (f x) = a • C.equivFun (C.equivFun.symm (σ ∘ B.equivFun x))
  rwa [C.equivFun.apply_symm_apply]

end GI.Height.OuterBudget.Symp.Planes
