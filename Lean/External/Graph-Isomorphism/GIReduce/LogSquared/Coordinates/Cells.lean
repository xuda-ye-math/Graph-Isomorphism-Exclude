module

public import GIReduce.LogSquared.Coordinates.Mover

@[expose] public section

/-!
# A compact answer on the original cover from each stabilizer call
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine.Frame GI.FiniteAlgebra.Transport
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

namespace MatchTable

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F)) (x : N.VectorPair)

variable (i j : Fin (Fintype.card A.I)) {b : ℕ}

def lift [DecidableEq P] {g : N.G} (h : A.numbered.labels.act i g = j)
    (r : Dispatch.Result (fixed A (Coordinate.Chart.back x g) i) 0 b) :
    Coordinate.Cell N (table A x i j) b where
  reply := Coordinate.compress N
    (Dispatch.Result.shift (A.numbered.labels.stabilizer i).subtype g r.answer)
  exact := by
    rw [Coordinate.compress_exact,Dispatch.Result.shift_exact,r.correct]
    exact fixed_image A x i j h
  work := r.work
  bound := by simpa only [add_zero,zero_add,mul_one] using r.bound

abbrev Local (b : ℕ) :=
  ∀ (y : N.VectorPair) k, Dispatch.Result (fixed A y k) 0 b

def solve [DecidableEq P] (L : Local A b) : Coordinate.Cell N (table A x i j) b :=
  match h : mover A i j with
  | none => ⟨N.reject,(empty A x i j h).symm,0,Nat.zero_le _⟩
  | some g => lift A x i j (hits A i j h) (L (Coordinate.Chart.back x g) i)

end MatchTable
end

end GI.LogSquared.Coordinates

