module

public import GITheory.LogSquared.Positions.MixedPrice
public import GITheory.LogSquared.Positions.Commute
public import GITheory.Position.Algebra.Family

@[expose] public section

/-!
# Testing one heavy coordinate at a time after locking the light coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open GI.Position
variable {G I Q : Type} [Group G] [Group Q] (A : Named G I) (f : G →* Q)

def JointFaithful :=
  ∀ g, f g = 1 → (∀ i v, (A.action i).act g v = v) → g = 1

def kernel (i : I) := (A.action i).vectors.toPerm.ker

instance normal_kernel (i : I) : (kernel A i).Normal := MonoidHom.normal_ker _

def locked (x : A.Frame) := A.row x ⊓ f.ker

def testRow (x : A.Frame) : Option I → Subgroup G
  | none => locked A f x
  | some i => locked A f x ⊓ kernel A i

def rows (r : ℕ) : Set (Subgroup G) :=
  {L | ∃ x, A.length x ≤ 4*r ∧ ∃ i, L = testRow A f x i}

theorem together (hj : JointFaithful A f) {g l : G} (he : f g = f l)
    (h : ∀ i v, (A.action i).act g v = (A.action i).act l v) : g = l := by
  apply mul_inv_eq_one.mp
  apply hj
  · rw [map_mul,he,map_inv,mul_inv_cancel]
  intro i v
  rw [GI.FiniteAlgebra.LinearRight.act_mul,h,← GI.FiniteAlgebra.LinearRight.act_mul,
    mul_inv_cancel,GI.FiniteAlgebra.LinearRight.act_one]

variable [Fintype I] (Y : Subgroup G)

theorem locked_commute (hj : JointFaithful A f) :
    ∀ y ∈ Y, ∀ l ∈ locked A f (A.witness Y), Commute y l := by
  intro y hy l hl
  have he := MonoidHom.mem_ker.mp hl.2
  change y*l = l*y
  apply together A f hj
  · rw [map_mul,map_mul,he,mul_one,one_mul]
  exact A.commute_local Y hy hl.1

end Mixed

end GI.LogSquared.Positions
end

