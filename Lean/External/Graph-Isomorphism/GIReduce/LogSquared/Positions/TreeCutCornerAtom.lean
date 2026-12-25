module

public import GIReduce.LogSquared.Positions.TreeCutCornerJoint

@[expose] public section

/-!
# Single-entry operators in the product of opposite endomorphism rings
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
variable {J : Type} [DecidableEq J] (b : J → RingFrame F)

abbrev cols (f : RingFrame F) := f.R × f.W
abbrev cov (f : RingFrame F) := cols f →ₗ[f.E] f.E
abbrev frameRing := ∀ i, frameEnd (b i)

def atom (i : J) (x : cols (b i)) (α : cov (b i)) : frameRing b :=
  Pi.single i (op (α.smulRight x))

variable (i : J)

theorem atom_add (x y : cols (b i)) (α : cov (b i)) :
    atom b i (x+y) α = atom b i x α + atom b i y α := by
  unfold atom
  rw [← Pi.single_add,← op_add]
  congr 2
  apply LinearMap.ext
  exact fun v => smul_add (α v) x y

theorem atom_mul (x y : cols (b i)) (α β : cov (b i)) :
    atom b i x α * atom b i y β = atom b i (β x • y) α := by
  unfold atom
  rw [← Pi.single_mul,← op_mul]
  congr 2
  apply LinearMap.ext
  intro v
  change β (α v • x) • y = α v • β x • y
  rw [map_smul,smul_eq_mul,mul_smul]

theorem atom_right (x : cols (b i)) (α : cov (b i)) (c : frameRing b) :
    atom b i x α * c = atom b i ((c i).unop x) α := by
  unfold atom
  rw [← Pi.single_mul_left]
  congr 1
  apply unop_injective
  exact LinearMap.ext fun v => map_smul (c i).unop (α v) x

theorem atom_disjoint (j : J) (h : i ≠ j) (x : cols (b i)) (y : cols (b j))
    (α : cov (b i)) (β : cov (b j)) :
    atom b i x α * atom b j y β = 0 := by
  unfold atom
  rw [← Pi.single_mul_left,Pi.single_eq_of_ne h,mul_zero,Pi.single_zero]

end Cut

end Mixed
end GI.LogSquared.Positions
end

