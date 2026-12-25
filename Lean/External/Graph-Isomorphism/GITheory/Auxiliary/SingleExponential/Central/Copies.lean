module

public import GITheory.Auxiliary.SingleExponential.Central.Expansion
public import GITheory.Auxiliary.SingleExponential.Central.LinearCode
public import GITheory.Auxiliary.SingleExponential.Central.Descent

@[expose] public section

/-!
# Descent of a prescribed orbit

A vector supported on one original label can realize arbitrary data in
each chosen copy above it. This gives uniqueness without dividing by
the number of copies.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Operators Module Matrix
open scoped Kronecker

variable {F G I : Type} [Field F] [Group G]

namespace Prescription

variable {X J : Type} [Fintype X] [DecidableEq X] {π : G →* Equiv.Perm X}

namespace Expansion

variable {P : Prescription F G I} (E : P.Expansion π J)

open Encoding Slices

variable [Fintype J] [DecidableEq J] {T : Type} [Fintype T] [DecidableEq T]
    (C : Coupling E.R E.B.L E.B.D T) (hc : C.d = E.B.matrix)

theorem moving_apply (g : G) (A : J → Matrix (P.Axes E.B.i) (P.Axes E.B.i) E.B.L)
    (w : E.Space) (z : J) :
    E.part (w ᵥ* Slices.moving (E.R.ρ.actEquiv g) A) (E.R.ρ.act z g) = E.part w z ᵥ* A z := by
  funext x
  change (∑ y : E.Z, w y * Slices.moving (E.R.ρ.actEquiv g) A y (E.R.ρ.actEquiv g z,x)) = _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single z]
  · simp [Slices.moving,table,part,Matrix.vecMul,dotProduct]
  · intro y _ hy
    have he : E.R.ρ.act y g ≠ E.R.ρ.act z g := fun h => hy ((E.R.ρ.actEquiv g).injective h)
    simp [Slices.moving,table,he]
  simp

include hc in
theorem descent : Descent E.copies C.permit P.Allowed := by
  constructor
  · intro g S
    rw [E.criterion]
    constructor
    · intro h
      choose A hA using h
      refine ⟨_,⟨A,rfl⟩,fun w => ?_⟩
      apply funext
      rintro ⟨y,x⟩
      obtain ⟨z,rfl⟩ := (E.R.ρ.actEquiv g).surjective y
      have he := E.moving_apply g (C.front g A) (E.copies w) z
      simp only [Coupling.front,hc] at he
      exact congrFun (he.trans (hA z w).symm) x
    rintro ⟨_,⟨A,rfl⟩,h⟩ z
    refine ⟨A z,fun w => ?_⟩
    have he := E.moving_apply g (C.front g A) (E.copies w) z
    rw [← h]
    simp only [Coupling.front,hc] at he
    exact he
  rintro g S _ _ ⟨A,rfl⟩ ⟨B,rfl⟩ h k
  apply LinearMap.ext
  intro w
  funext y
  obtain ⟨y,x⟩ := y
  obtain ⟨z,rfl⟩ := (E.R.ρ.actEquiv g).surjective y
  obtain ⟨u,hu⟩ := E.read_onto z (E.part w z)
  dsimp only at hu
  have he := congrArg (fun v => E.part v (E.R.ρ.act z g)) ((h u).trans (k u).symm)
  change E.part (E.copies u ᵥ* Slices.moving _ _) _ = E.part (E.copies u ᵥ* Slices.moving _ _) _ at he
  rw [E.moving_apply,E.moving_apply,hu] at he
  have hv := (E.moving_apply g (C.front g A) w z).trans
    (he.trans (E.moving_apply g (C.front g B) w z).symm)
  exact congrFun hv x

end Expansion

end Prescription
end GI.Auxiliary.SingleExponential.Central
