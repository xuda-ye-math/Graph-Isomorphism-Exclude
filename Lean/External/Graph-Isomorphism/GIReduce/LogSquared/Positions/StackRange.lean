module

public import GIReduce.LogSquared.Positions.StackAction

@[expose] public section

/-!
# The label coset of a stacked comparison is exactly the subspace transporter
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace Stack
variable {F S V R : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [AddCommGroup R] [Module F R]

theorem basis_change (x y : R →ₗ[F] V) (hx : Function.Injective x)
    (hy : Function.Injective y) :
    (∃ u : (End F R)ˣ, x.comp u.val = y) ↔ x.range = y.range := by
  constructor
  · rintro ⟨u,rfl⟩
    exact (LinearMap.range_comp_of_range_eq_top x
      (LinearMap.range_eq_top.mpr (LinearMap.GeneralLinearGroup.toLinearEquiv u).surjective)).symm
  intro h
  let e := LinearEquiv.ofInjective x hx
  let f := (LinearEquiv.ofInjective y hy).trans (LinearEquiv.ofEq _ _ h.symm)
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (f.trans e.symm),?_⟩
  exact LinearMap.ext (fun v => congrArg Subtype.val (e.apply_symm_apply (f v)))

variable (ρ : ProjectiveRight F S V) (x y : R →ₗ[F] V)
    (hx : Function.Injective x) (hy : Function.Injective y)

include hx hy in
theorem exact_set :
    mixedSet (action R ρ) (End F R) x y =
    {g | x.range.map (ρ.act g).toLinearMap = y.range} := by
  ext g
  change (∃ u : (End F R)ˣ, ((ρ.act g).toLinearMap.comp x).comp u.val = y) ↔
    x.range.map (ρ.act g).toLinearMap = y.range
  rw [basis_change ((ρ.act g).toLinearMap.comp x) y (fun _ _ he => hx ((ρ.act g).injective he)) hy,LinearMap.range_comp]

end Stack

end Mixed
end GI.LogSquared.Positions
end

