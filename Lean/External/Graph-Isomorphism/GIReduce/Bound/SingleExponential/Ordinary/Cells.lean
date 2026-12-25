module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Table.SingleExponential.Cells

@[expose] public section

/-!
# A common chart on both sides of the ordinary call

The structural call-count argument is monotone in the local cell
allowance. Increasing that allowance changes no generator list or
representative. In particular, the serialized input is the same table,
including the order of generators in every nonempty cell.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Plan

variable {p d b c : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (A : Plan N b) (h : b ≤ c)

def extendBudget : Plan N c where
  chart := A.chart
  setup := A.setup
  limit := A.limit.trans h
  localSolve y i :=
    let z := A.localSolve y i
    ⟨z.reply,z.exact,z.short,z.work,z.bound.trans h⟩

theorem same_matrix (x : N.VectorPair) :
    ((A.extendBudget h).engine le_rfl).matrix x = (A.engine le_rfl).matrix x := by
  funext i j
  change (A.chart.solve x i j (A.extendBudget h).localSolve).reply.data =
    (A.chart.solve x i j A.localSolve).reply.data
  unfold Chart.solve
  split <;> rfl

theorem same_input (x : N.VectorPair) :
    ((A.extendBudget h).engine le_rfl).input x = (A.engine le_rfl).input x := by
  unfold Engine.input
  congr 1
  exact A.same_matrix h x

end GI.Vector.Affine.Frame.Coordinate.Chart.Plan

namespace GI.SingleExponential.Frames

open GI.Vector.Affine.Frame.Coordinate

variable {β : ℕ}

theorem limit_le {d : ℕ} (hd : 5 ≤ d) (m : ℕ) :
    cellLimit β d m ≤ GI.Enumeration.cellLimit β d m :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    ((Scales.mk d).W_le_F.trans (GI.Enumeration.old_work_le hd))) _

variable [Cells β]

/-- Use the shorter plan as a particular instance of the structural service. -/
@[instance_reducible] def structuralCells : GI.Enumeration.Cells β where
  solve C hd main :=
    let z := Cells.solve C hd main
    ⟨z.val.extendBudget (limit_le hd _),z.property⟩

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    (hd : 5 ≤ d) (main : GI.CFSG.Factors)

theorem same_table (x : N.VectorPair) :
    letI := structuralCells (β := β)
    (C.enumerationTable hd main).input x = (C.singleExponentialTable hd main).input x :=
  (C.singleExponentialPlan hd main).same_input (limit_le hd _) x

end GI.SingleExponential.Frames
