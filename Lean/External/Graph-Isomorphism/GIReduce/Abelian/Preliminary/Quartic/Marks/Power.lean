module

public import GITheory.Group.Simple.Permutation

@[expose] public section

/-!
# Faithful marks for a direct power

An automorphism permutes the simple factors. At each source factor it
induces an automorphism of the common simple group. Apply a faithful
action of that group of automorphisms to the second coordinate.
-/

noncomputable section

namespace GI.Abelian.Heavy.Marks

open GI.Simple Function

variable {I T X : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

def component (e : MulAut (I → T)) (i : I) : MulAut T where
  toFun x := e (fun _ => x) (factorPerm e i)
  invFun x := e.symm (fun _ => x) i
  left_inv x := by
    have h := (moves_factorPerm e i).symm.coordinate_eq
      (fun _ => e (fun _ => x) (factorPerm e i)) (e (fun _ => x)) rfl
    rw [e.symm_apply_apply] at h
    exact h
  right_inv x := by
    have h := (moves_factorPerm e i).coordinate_eq
      (fun _ => e.symm (fun _ => x) i) (e.symm (fun _ => x)) rfl
    rw [e.apply_symm_apply] at h
    exact h
  map_mul' x y := congrFun (map_mul e (fun _ => x) (fun _ => y)) _

theorem coordinate (e : MulAut (I → T)) (i : I) (g : I → T) :
    component e i (g i) = e g (factorPerm e i) :=
  (moves_factorPerm e i).coordinate_eq _ _ rfl

theorem component_mul (e f : MulAut (I → T)) (i : I) :
    component (e * f) i = component e (factorPerm f i) * component f i := by
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply]
  change e (f (fun _ => x)) (factorPerm (e*f) i) =
    component e (factorPerm f i) (f (fun _ => x) (factorPerm f i))
  rw [coordinate, map_mul]
  rfl

variable (ρ : MulAut T →* Equiv.Perm X)

def shift (e : MulAut (I → T)) (p : I × X) :=
  (factorPerm e p.1, ρ (component e p.1) p.2)

theorem shift_one (p : I × X) : shift ρ 1 p = p := by
  have h : component (1 : MulAut (I → T)) p.1 = 1 := by
    apply MulEquiv.ext
    intro x
    rfl
  simp [shift, h]

theorem shift_mul (e f : MulAut (I → T)) (p : I × X) :
    shift ρ (e * f) p = shift ρ e (shift ρ f p) := by
  simp only [shift, component_mul, map_mul, Equiv.Perm.mul_apply]

def action : MulAut (I → T) →* Equiv.Perm (I × X) where
  toFun e := {
    toFun := shift ρ e
    invFun := shift ρ e⁻¹
    left_inv x := by rw [← shift_mul, inv_mul_cancel, shift_one]
    right_inv x := by rw [← shift_mul, mul_inv_cancel, shift_one]
  }
  map_one' := Equiv.ext (shift_one ρ)
  map_mul' e f := Equiv.ext (shift_mul ρ e f)

theorem faithful [Nonempty X] (hρ : Injective ρ) : Injective (action (I := I) ρ) := by
  intro e f h
  have same (i : I) (x : X) : shift ρ e (i,x) = shift ρ f (i,x) :=
    DFunLike.congr_fun h (i,x)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  apply MulEquiv.ext
  intro g
  funext j
  obtain ⟨i,rfl⟩ := (factorPerm e).surjective j
  have he : factorPerm e i = factorPerm f i := congrArg Prod.fst (same i x)
  have hf : component e i = component f i :=
    hρ (Equiv.ext fun y => congrArg Prod.snd (same i y))
  rw [← coordinate, hf, coordinate, he]

end GI.Abelian.Heavy.Marks
