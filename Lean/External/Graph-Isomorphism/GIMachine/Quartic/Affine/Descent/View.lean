module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Data
public import GIReduce.Vector.Affine.Descent.Solver

@[expose] public section

/-!
# Numbering preserved by quotient descent

The permutation cover is unchanged on an upper call. A residual call
uses the same ordered points and the restriction of the action to the
returned homogeneous subgroup.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine

variable {d p m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]

structure View (M : GI.Vector.Affine.Frame.{0,0,0} p P d) (u : M.G →* Perm m) where
  e : P ≃ Fin m
  points : M.points.map e = List.finRange m
  action : ∀ g y, e (M.π.toPerm g y) = u g (e y)

namespace View

variable {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m} (v : View M u)

theorem numbered : v.e.permCongrHom.toMonoidHom.comp M.π.toPerm = u := by
  apply MonoidHom.ext
  intro g
  apply Equiv.ext
  intro y
  change v.e (M.π.toPerm g (v.e.symm y)) = u g y
  rw [v.action,Equiv.apply_symm_apply]

include v in
theorem faithful : Function.Injective u := by
  rw [← v.numbered]
  exact v.e.permCongrHom.injective.comp M.faithful

include v in
theorem size : Fintype.card P = m :=
  (Fintype.card_congr v.e).trans (Fintype.card_fin m)

include v in
theorem length : M.points.length = m := by
  have h := congrArg List.length v.points
  rwa [List.length_map,List.length_finRange] at h

def upper (C : M.Cut) : View C.upper u := ⟨v.e,v.points,v.action⟩

def lower (C : M.Cut) (l : List M.G) :
    View (C.lower.restrict l) (u.comp (listGroup l).subtype) :=
  ⟨v.e,v.points,fun g y => v.action g.val y⟩

end View

end GI.RAM.First.Quartic.Inflation.Affine.Descent
