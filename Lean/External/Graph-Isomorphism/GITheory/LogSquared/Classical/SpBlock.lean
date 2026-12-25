module

public import GITheory.LogSquared.Classical.SpPlane
public import GITheory.LogSquared.Classical.OrthogonalStep

@[expose] public section

/-!
# The smaller symplectic group acting on the perpendicular summand
-/

namespace GI.LogSquared.Classical.Twist.Data.Symplectic
open CFSG.Open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

def block (l : StatedSp n F) : Plane n F ≃ₗ[F] Plane n F :=
  (LinearEquiv.refl F F).prodCongr ((act l).prodCongr (LinearEquiv.refl F F))

theorem block_form (l : StatedSp n F) (x y : Plane n F) :
    (form n F).plane (block l x) (block l y) = (form n F).plane x y := by
  exact congrArg (fun r => x.1*y.2.2 - x.2.2*y.1 + r) (invariant l x.2.1 y.2.1)

def embed : StatedSp n F →* StatedSp (n+1) F where
  toFun l := fromPlane (block l) (block_form l)
  map_one' := by
    apply motion_injective
    rw [map_one]
    ext1 x
    change planeAct (fromPlane _ _) x = x
    rw [planeAct_fromPlane]
    exact Prod.ext rfl (Prod.ext (act_one x.2.1) rfl)
  map_mul' l k := by
    apply motion_injective
    rw [map_mul]
    ext1 x
    change planeAct (fromPlane _ _) x = planeAct (fromPlane _ _) (planeAct (fromPlane _ _) x)
    rw [planeAct_fromPlane,planeAct_fromPlane,planeAct_fromPlane]
    exact Prod.ext rfl (Prod.ext (act_mul l k x.2.1) rfl)

theorem planeAct_embed (l : StatedSp n F) (x : Plane n F) :
    planeAct (embed l) x = (x.1,act l x.2.1,x.2.2) :=
  planeAct_fromPlane (block l) (block_form l) x

def inside : Col n F →+ Col (n+1) F where
  toFun v := coords.symm (0,v,0)
  map_zero' := by change coords.symm 0 = _; exact map_zero _
  map_add' v w := by
    rw [← map_add]
    simp

theorem coords_inside (x : Col n F) : coords (inside x) = (0,x,0) :=
  LinearEquiv.apply_symm_apply _ _

theorem inclusion : Inclusion (form n F).value (form (n+1) F).value shift shift embed inside := by
  constructor
  · intro x y
    change bracket _ _ = bracket x y
    rw [← coords_form,coords_inside,coords_inside]
    simp [Alternating.plane]
    rfl
  · intro g x
    apply coords.injective
    change coords (act (embed g) (inside x)) = coords (inside (act g x))
    rw [← planeAct_eq,coords_inside,planeAct_embed,coords_inside]
  intro y
  obtain ⟨⟨a,u,b⟩,rfl⟩ := coords.symm.surjective y
  refine ⟨u,coords.symm (a,0,b),?_,?_,?_⟩
  · apply coords.injective
    rw [map_add,coords_inside]
    simp
  · intro g
    apply coords.injective
    change planeAct (embed g) (a,0,b) = _
    rw [planeAct_embed,LinearEquiv.apply_symm_apply,map_zero]
  intro x
  change bracket _ _ = 0 ∧ bracket _ _ = 0
  rw [← coords_form,← coords_form,coords_inside,LinearEquiv.apply_symm_apply]
  simp [Alternating.plane]

end
end GI.LogSquared.Classical.Twist.Data.Symplectic
