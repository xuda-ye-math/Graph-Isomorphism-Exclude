module

public import GITheory.LogSquared.Classical.OddRows
public import CFSG.Open.StatedDefs
public import GITheory.Group.Symplectic.Matrix

@[expose] public section

/-!
# The alternating form on the columns of the catalogue group
-/

namespace GI.LogSquared.Classical.Twist.Data.Symplectic
open CFSG.Open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

abbrev Col (n : ℕ) (F : Type) := Fin n ⊕ Fin n → F

def bracket (x y : Col n F) : F :=
  ∑ i : Fin n, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))

theorem bracket_linear (x : Col n F) (t : F) (y : Col n F) :
    bracket x (t • y) = t * bracket x y := by
  simp only [bracket,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

def form (n : ℕ) (F : Type) [Field F] : Alternating F (Col n F) where
  value :=
    { toFun := fun x =>
        { toFun := bracket x
          map_zero' := by simp [bracket]
          map_add' := fun y z => by
            simp only [bracket,Pi.add_apply,← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring }
      map_zero' := by ext; simp [bracket]
      map_add' := fun x y => by
        apply AddMonoidHom.ext
        intro z
        change bracket (x+y) z = bracket x z + bracket y z
        simp only [bracket,Pi.add_apply,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring }
  alt x := by simp [bracket,mul_comm]
  unit x hx := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    cases i with
    | inl j =>
      refine ⟨Pi.single (.inr j) (-(x (.inl j))⁻¹),?_⟩
      change bracket _ _ = _
      simp [bracket,Pi.single_apply,ite_mul,inv_mul_cancel₀ hi]
    | inr j =>
      refine ⟨Pi.single (.inl j) (x (.inr j))⁻¹,?_⟩
      change bracket _ _ = _
      simp [bracket,Pi.single_apply,ite_mul,inv_mul_cancel₀ hi]

theorem bracket_matrix (x y : Col n F) :
    x ⬝ᵥ (J (Fin n) F *ᵥ y) = -bracket x y := by
  rw [J,fromBlocks_mulVec,zero_mulVec,zero_mulVec,neg_mulVec,one_mulVec,one_mulVec,
    zero_add,add_zero,dotProduct,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Function.comp_apply,bracket,
    ← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end
end GI.LogSquared.Classical.Twist.Data.Symplectic
