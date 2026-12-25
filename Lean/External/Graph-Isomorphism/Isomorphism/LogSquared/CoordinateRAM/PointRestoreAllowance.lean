module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreJoin

@[expose] public section

/-! # Use any observable upper bound without changing the traversal order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)


def Allowance (Γ : Formula.Context α) (x : α → PointBoard) : Prop :=
  ∃ n, Num Γ n ∧ ∀ i, bound (x i) ≤ n i

omit [∀ i, Fintype (x i).I] in
theorem allowance {m v : α → ℕ} (hm : Num Γ m) (hv : Num Γ v)
    (mass : ∀ i, (x i).costNames ≤ m i) (slots : ∀ i, 2 ^ (x i).u ≤ v i) :
    Allowance Γ x := by
  refine ⟨_,Cap.fixed_power (hm.mul hv) GI.LogSquared.Positions.Mixed.Chart.rate,fun i => ?_⟩
  unfold bound
  rw [Nat.mul_comm, pow_mul, pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (mass i) (slots i)) _

theorem same {n : α → ℕ} (le : ∀ i, bound (x i) ≤ n i) (i : α) :
    let k := joined (x i) (h i) (main i) (z i)
    let D := points (x i) (z i)
    transversals (internal (z i).generators) (n i) D.ρ D.points D.faithful D.covers k =
      tails (x i) (h i) (main i) (z i) := by
  let _ := (x i).upper_finite
  let k := joined (x i) (h i) (main i) (z i)
  let D := points (x i) (z i)
  have hb := index (x i) (h i) (main i) (z i)
  have e := sameScan (listGroup k) (Sift.fastMember D.ρ D.points k)
    (Sift.fastMember_correct D.ρ D.faithful D.points D.covers k)
    (internal (z i).generators) (internal_generated _) (hb.trans (le i)) hb
  dsimp only [tails, Selection.reps, transversals]
  with_reducible_and_instances exact e.1

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
