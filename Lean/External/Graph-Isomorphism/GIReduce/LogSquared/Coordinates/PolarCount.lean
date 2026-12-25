module

public import GIReduce.LogSquared.Coordinates.PolarSums

@[expose] public section

/-! # The threshold and the eight-dimensional drop determine the exact row count -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Orthogonal GI.LogSquared.Classical.Polar Module

namespace TensorIndex

variable {F W K M : Type} [Field F] [AddCommGroup W] [Module F W] [Finite F] [Finite W]
    {Q : QuadraticForm F W} [Field K] [AddCommGroup M] [Module K M]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [DecidableEq F]

theorem polarCount (l : Dual (ZMod p) F) (r : List (F × F))
    (S : Schedule F Q) (ρ : ProjectiveRight K (omegaGroup Q) M) :
    (S.rows l r ρ).length = (finrank F W - 12) / 8 := by
  induction S with
  | last small =>
    rw [Schedule.rows,List.length_nil]
    omega
  | next B c h t m d tail ih =>
    rw [rows_next,List.length_cons,ih]
    have := c.dim
    have := d.dimension
    omega

end TensorIndex
end GI.LogSquared.Coordinates.Native
end
