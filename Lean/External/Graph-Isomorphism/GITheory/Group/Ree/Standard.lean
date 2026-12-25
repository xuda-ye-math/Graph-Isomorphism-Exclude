module

public import GITheory.Group.Ree.Torus

@[expose] public section

/-!
# The small Ree matrix model

The remaining generators are those of
[Bäärnhielm, §3, equations (3.1), (3.2), (3.5)](https://arxiv.org/pdf/1206.0411#page=4).
Writing the field automorphism separately keeps the seven-dimensional
matrix identities independent of the extension degree.
-/

namespace GI.Ree

open Matrix
variable {F : Type*} [Field F] (π : F ≃+* F)

def alpha (x : F) : Mat F :=
  !![1,π x,0,0,-(π x)^3*x,-(π x)^3*x^2,(π x)^4*x^2;
     0,1,x,π x*x,-(π x)^2*x,0,-(π x)^3*x^2;
     0,0,1,π x,-(π x)^2,0,(π x)^3*x;
     0,0,0,1,π x,0,0;
     0,0,0,0,1,-x,π x*x;
     0,0,0,0,0,1,-π x;
     0,0,0,0,0,0,1]

def beta (x : F) : Mat F :=
  !![1,0,-π x,0,-x,0,-π x*x;
     0,1,0,π x,0,-(π x)^2,0;
     0,0,1,0,0,0,x;
     0,0,0,1,0,π x,0;
     0,0,0,0,1,0,π x;
     0,0,0,0,0,1,0;
     0,0,0,0,0,0,1]

theorem alpha_unit (x : F) : IsUnit (alpha π x) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have h : (alpha π x).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  rw [Matrix.det_of_isUpperTriangular h,Fin.prod_univ_seven]
  simp [alpha]

theorem beta_unit (x : F) : IsUnit (beta π x) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have h : (beta π x).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  rw [Matrix.det_of_isUpperTriangular h,Fin.prod_univ_seven]
  simp [beta]

noncomputable def reversal (F : Type*) [Field F] : (Mat F)ˣ :=
  ((Group.isUnit Fin.revPerm).map (Matrix.permMatrixHom (R := F))).neg.unit

variable [CharP F 3]

def group : Subgroup (Mat F)ˣ :=
  Subgroup.closure {g | (∃ x, g = (alpha_unit π x).unit) ∨
    (∃ x, g = (beta_unit π x).unit) ∨ (∃ x, g = center π x) ∨
      (∃ c, g = torus π c) ∨ g = reversal F}

def root (x : F) : group π :=
  ⟨center π x,Subgroup.subset_closure (Or.inr (Or.inr (Or.inl ⟨x,rfl⟩)))⟩

noncomputable def diagonal (c : Fˣ) : group π :=
  ⟨torus π c,Subgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl ⟨c,rfl⟩))))⟩

theorem power : PowerScalars (group π) F 1 := by
  refine ⟨root π,?_,fun x y => ?_,fun c => ⟨diagonal π c,fun x => ?_⟩⟩
  · intro x y he
    exact gamma_injective π (congrArg (fun g : group π => g.val.val) he)
  · exact Subtype.ext (Units.ext (gamma_add π x y))
  · rw [pow_one]
    exact Subtype.ext (Units.ext (scale π c x))

theorem order [Finite F] : Nat.card (group π) ≤ Nat.card F ^ 49 := by
  have hi : Function.Injective (fun g : group π => g.val.val) :=
    Units.val_injective.comp Subtype.val_injective
  have h := Nat.card_le_card_of_injective _ hi
  rw [Matrix.card_matrix,Nat.card_fin] at h
  exact h

end GI.Ree
