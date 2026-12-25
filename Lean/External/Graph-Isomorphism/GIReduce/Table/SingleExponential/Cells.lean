module

public import GITheory.Bound.SingleExponential.Scale
public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Actual

@[expose] public section

/-!
# A common chart with a single-exponential allowance

The table retains the labels of the chosen chart. Its stabilizer
operations are local, with one dimension bound for setup and for each
entry. The number of entries follows from the chart's row count, even
when a label records additional choices on moving factors.
-/

namespace GI.SingleExponential

open GI.Vector.Affine.Frame.Coordinate GI.Bound

def cellLimit (power d dimension : ℕ) :=
  (workScale d * (dimension + 1)) ^ power

class Cells (power : outParam ℕ) where
  solve : ∀ {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (_C : N.Chief) (_hd : 5 ≤ d)
    (_main : GI.CFSG.Factors),
    {A : Chart.Plan N (cellLimit power d N.dimension) //
      N.action.left.ker ≤ A.chart.labels.toPerm.ker}

variable {β : ℕ}

def cellPrice [Cells β] (k : ℕ) : Monomial := ⟨β, (k + 1) * β⟩

theorem cellLimit_le [Cells β] {d n m k : ℕ} (hn : 2 ≤ n) (hm : m ≤ n^k) :
    cellLimit β d m ≤ (cellPrice k).eval (workScale d) n := by
  have h : m + 1 ≤ n^(k + 1) := by
    rw [Nat.pow_succ]
    exact (Nat.add_le_add hm (Nat.one_le_pow _ _ (by omega))).trans
      ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ hn))
  rw [cellLimit,cellPrice,Monomial.eval,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _

end GI.SingleExponential

namespace GI.Vector.Affine.Frame.Chief

open GI.SingleExponential GI.Vector.Affine.Frame.Coordinate

variable {β : ℕ} [Cells β] {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (hd : 5 ≤ d) (main : GI.CFSG.Factors)

def singleExponentialPlan : Chart.Plan N (cellLimit β d N.dimension) :=
  (Cells.solve C hd main).val

def singleExponentialTable :
    Engine N (cellLimit β d N.dimension + (C.singleExponentialPlan hd main).chart.allowance) :=
  (C.singleExponentialPlan hd main).engine le_rfl

theorem singleExponentialTable_fixed :
    N.action.left.ker ≤ (C.singleExponentialTable hd main).chart.labels.toPerm.ker :=
  (Cells.solve C hd main).property

end GI.Vector.Affine.Frame.Chief
