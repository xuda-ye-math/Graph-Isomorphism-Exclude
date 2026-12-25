module

public import Isomorphism.LogSquared.FrameRAM.GradeProduct

@[expose] public section

/-! # Keep only a basis after each multiplication by the radical -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Powers
variable {p m n : ℕ} [Fact p.Prime] {A V : Type} [Ring A] [AddCommGroup V]
    [Algebra (ZMod p) A] [Module (ZMod p) V] [Module A V] [IsScalarTower (ZMod p) A V]
    (r : List A) (vs : List V)

variable (b : Basis (Fin n) (ZMod p) V)

def level : ℕ → List V
  | 0 => (Coordinates.fromBasis b).gens
  | j+1 => basisRows b (images r (level j))

theorem level_span
    (hr : rowSpan (ZMod p) r = (Ring.jacobson A).restrictScalars (ZMod p)) (j : ℕ) :
    rowSpan (ZMod p) (level r b j) = (Blocks.stage A V j).restrictScalars (ZMod p) := by
  induction j with
  | zero =>
    rw [level,Blocks.stage_zero]
    exact rowSpan_basis b
  | succ j ih =>
    rw [level,(basisRows_correct b _).2.1,Blocks.stage_next]
    exact span r _ _ hr ih

open GI.RAM.Quartic.Elimination

omit [Algebra (ZMod p) A] [IsScalarTower (ZMod p) A V] in
theorem space (j : ℕ) :
    let ds := (Coordinates.fromBasis b).tests
    (rows ds (level r b j)).length ≤ capacity p n ds.length := by
  intro ds
  have h : (level r b j).length ≤ n := by
    cases j with
    | zero =>
      change ((List.finRange n).map b).length ≤ n
      simp
    | succ j => exact (basisRows_correct b _).1
  exact (rows_length ds _).trans
    (Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h))

end Powers

end GI.LogSquared.FrameRAM
end
