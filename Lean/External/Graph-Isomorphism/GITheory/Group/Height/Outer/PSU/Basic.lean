module

public import GITheory.Group.Unitary.Matrix

@[expose] public section

/-!
# A hyperbolic chart for the special unitary group

The first and last coordinates span a hyperbolic plane. The middle
coordinates carry the standard Hermitian form. The affine chart of
isotropic lines consists of the admissible pairs.
-/

namespace GI.Height.OuterBudget.Unitary

abbrev V (ι F : Type*) := F × (ι → F) × F

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

def B (x y : ι → F) : F := ∑ i, star (x i) * y i

def form (v w : V ι F) : F :=
  star v.1 * w.2.2 + star v.2.2 * w.1 + B v.2.1 w.2.1

def Admissible (x : ι → F) (z : F) : Prop := z + star z = -B x x

noncomputable def SU (ι F : Type*) [Field F] [StarRing F] [Fintype ι] :
    Subgroup (V ι F ≃ₗ[F] V ι F) :=
  ClassicalGroup.isometries form ⊓ LinearEquiv.det.ker

theorem mem_SU (g : V ι F ≃ₗ[F] V ι F) :
    g ∈ SU ι F ↔ (∀ v w, form (g v) (g w) = form v w) ∧ LinearEquiv.det g = 1 := Iff.rfl

theorem preserve (g : SU ι F) (v w : V ι F) : form (g.val v) (g.val w) = form v w :=
  g.property.1 v w

theorem determinant (g : SU ι F) : LinearEquiv.det g.val = 1 := g.property.2

theorem mul_apply (g h : SU ι F) (v : V ι F) : (g*h).val v = g.val (h.val v) := rfl

@[simp] theorem B_zero (x : ι → F) : B x 0 = 0 := by simp [B]

@[simp] theorem zero_B (x : ι → F) : B 0 x = 0 := by simp [B]

theorem B_add (x y z : ι → F) : B x (y+z) = B x y + B x z := by
  simp [B,mul_add,Finset.sum_add_distrib]

theorem add_B (x y z : ι → F) : B (x+y) z = B x z + B y z := by
  simp [B,add_mul,Finset.sum_add_distrib]

theorem B_smul (x y : ι → F) (c : F) : B x (c • y) = c * B x y := by
  simp [B,Finset.mul_sum,mul_left_comm]

theorem smul_B (x y : ι → F) (c : F) : B (c • x) y = star c * B x y := by
  simp [B,Finset.mul_sum,mul_assoc]

@[simp] theorem star_B (x y : ι → F) : star (B x y) = B y x := by
  simp [B,star_sum,mul_comm]

end GI.Height.OuterBudget.Unitary
