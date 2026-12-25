module

public import GITheory.LogSquared.Classical.SpAction

@[expose] public section

/-!
# Separating the initial hyperbolic pair in column coordinates
-/

namespace GI.LogSquared.Classical.Twist.Data.Symplectic
open CFSG.Open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

abbrev Plane (n : ℕ) (F : Type) := F × Col n F × F

def coords : Col (n+1) F ≃ₗ[F] Plane n F where
  toFun x := (x (.inl 0),Sum.elim (fun i => x (.inl i.succ)) (fun i => x (.inr i.succ)),
    x (.inr 0))
  invFun y := Sum.elim (Fin.cons y.1 (fun i => y.2.1 (.inl i)))
    (Fin.cons y.2.2 (fun i => y.2.1 (.inr i)))
  left_inv x := by
    funext j
    cases j with
    | inl i => cases i using Fin.cases <;> simp
    | inr i => cases i using Fin.cases <;> simp
  right_inv y := by
    apply Prod.ext
    · simp
    apply Prod.ext
    · funext j
      cases j <;> simp
    simp
  map_add' x y := Prod.ext rfl (Prod.ext (by funext j; cases j <;> rfl) rfl)
  map_smul' a x := Prod.ext rfl (Prod.ext (by funext j; cases j <;> rfl) rfl)

theorem coords_form (x y : Col (n+1) F) :
    (form n F).plane (coords x) (coords y) = bracket x y := by
  unfold bracket
  rw [Fin.sum_univ_succ]
  rfl

def planeAct (g : StatedSp (n+1) F) : Plane n F ≃ₗ[F] Plane n F :=
  (coords.symm.trans (act g)).trans coords

theorem planeAct_apply (g : StatedSp (n+1) F) (x : Plane n F) :
    planeAct g x = coords (act g (coords.symm x)) := rfl

theorem planeAct_eq (g : StatedSp (n+1) F) (x : Col (n+1) F) :
    planeAct g (coords x) = coords (act g x) := by
  rw [planeAct_apply,LinearEquiv.symm_apply_apply]

theorem planeAct_inv (g : StatedSp (n+1) F) (x y : Plane n F) :
    (form n F).plane (planeAct g x) (planeAct g y) = (form n F).plane x y := by
  obtain ⟨u,rfl⟩ := coords.surjective x
  obtain ⟨v,rfl⟩ := coords.surjective y
  rw [planeAct_eq,planeAct_eq,coords_form,coords_form,invariant]

def motion : StatedSp (n+1) F →* Equiv.Perm (Plane n F) where
  toFun g := (planeAct g).toEquiv
  map_one' := by
    ext1 x
    change planeAct 1 x = x
    rw [planeAct_apply,act_one,LinearEquiv.apply_symm_apply]
  map_mul' g h := by
    ext1 x
    change planeAct (g*h) x = planeAct g (planeAct h x)
    rw [planeAct_apply,planeAct_apply,planeAct_apply,LinearEquiv.symm_apply_apply,act_mul]

theorem motion_injective : Function.Injective (motion (n := n) (F := F)) := by
  intro g h he
  refine ext fun x => coords.injective ?_
  rw [← planeAct_eq,← planeAct_eq]
  exact DFunLike.congr_fun he _

def fromPlane (e : Plane n F ≃ₗ[F] Plane n F)
    (h : ∀ x y, (form n F).plane (e x) (e y) = (form n F).plane x y) :
    StatedSp (n+1) F :=
  realize ((coords.trans e).trans coords.symm) (by
    intro x y
    rw [← coords_form,← coords_form]
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,h])

theorem planeAct_fromPlane (e : Plane n F ≃ₗ[F] Plane n F)
    (h : ∀ x y, (form n F).plane (e x) (e y) = (form n F).plane x y) (x : Plane n F) :
    planeAct (fromPlane e h) x = e x := by
  rw [planeAct_apply,fromPlane,act_realize]
  simp

end
end GI.LogSquared.Classical.Twist.Data.Symplectic
