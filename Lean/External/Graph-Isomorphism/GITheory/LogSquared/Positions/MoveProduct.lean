module

public import GITheory.LogSquared.Positions.MoveFirst
public import GITheory.LogSquared.Positions.MoveCover
public import Mathlib.GroupTheory.NoncommPiCoprod

@[expose] public section

/-!
# The central quotient of a commuting product of block groups
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement

structure Blocks (Q : Type) [Group Q] {I : Type} (D S : I → Type)
    [∀ i, Group (D i)] [∀ i, Group (S i)] where
  put : ∀ i, D i →* Q
  faithful : ∀ i, Injective (put i)
  commute : Pairwise fun i j => ∀ x y, Commute (put i x) (put j y)
  read : ∀ i, D i →* S i
  onto : ∀ i, Surjective (read i)
  central : ∀ i, (read i).ker = center (D i)

end Movement

namespace Movement
namespace Blocks
variable {Q I : Type} [Group Q] {D S : I → Type} [∀ i, Group (D i)] [∀ i, Group (S i)]
    (A : Blocks Q D S) [Fintype I]

def product : (∀ i, D i) →* Q := MonoidHom.noncommPiCoprod A.put A.commute

theorem image : A.product.range = ⨆ i, (A.put i).range :=
  MonoidHom.noncommPiCoprod_range _

theorem single [DecidableEq I] (i : I) (x : D i) :
    A.product (Pi.mulSingle i x) = A.put i x :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _

theorem kernel_central (x : ∀ i, D i) (hx : x ∈ A.product.ker) (i : I) :
    x i ∈ center (D i) := by
  classical
  apply mem_center_iff.mpr
  intro y
  have h : x * Pi.mulSingle i y * x⁻¹ = Pi.mulSingle i (x i * y * (x i)⁻¹) := by
    funext j
    by_cases he : j = i
    · subst j; simp
    simp [Pi.mulSingle_eq_of_ne he]
  have he := congrArg A.product h
  rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp hx,one_mul,inv_one,mul_one,
    A.single,A.single] at he
  exact (eq_mul_inv_iff_mul_eq.mp (A.faithful i he))

def extract : (∀ i, D i) →* ∀ i, S i :=
  MonoidHom.pi fun i => (A.read i).comp (Pi.evalMonoidHom D i)

omit [Fintype I] in
theorem extract_onto : Surjective A.extract := by
  intro t
  choose x hx using fun i => A.onto i (t i)
  exact ⟨x,funext hx⟩

theorem descend :
    ∃ p : A.product.range →* ∀ i, S i, Surjective p ∧
      ∀ x, p (A.product.rangeRestrict x) = A.extract x := by
  apply Simple.descend_range _ _ A.extract_onto
  intro x hx
  apply MonoidHom.mem_ker.mpr
  funext i
  exact MonoidHom.mem_ker.mp ((A.central i).symm ▸ A.kernel_central x hx i :
    x i ∈ (A.read i).ker)

def output := A.descend.choose

theorem output_onto : Surjective A.output := A.descend.choose_spec.1

theorem output_eval (x : ∀ i, D i) (i : I) :
    A.output (A.product.rangeRestrict x) i = A.read i (x i) :=
  congrFun (A.descend.choose_spec.2 x) i

end Blocks
end Movement

end GI.LogSquared.Positions
end

