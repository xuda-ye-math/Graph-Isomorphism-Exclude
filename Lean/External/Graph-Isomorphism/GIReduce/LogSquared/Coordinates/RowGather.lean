module

public import GIReduce.LogSquared.Coordinates.GenuineRow

@[expose] public section

/-! # Translate the target before evaluating a restricted row query -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
open GI.Position.Batches
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

namespace GenuineRow
variable {p d b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F)) (a : A.I)

abbrev sample (v : N.V) := A.q a (N.powerOver F v)

theorem back_sample (q : N.VectorPair) (g : A.labels.stabilizer a) :
    (A.fixed a).act g⁻¹ (sample A a q.target) =
      sample A a (Coordinate.Chart.back q g.val).target := by
  unfold sample
  rw [A.fixed_eq,N.actionOver_power]
  rfl

variable (K : Subgroup (A.labels.stabilizer a))
    (localSolve : ∀ v w, Dispatch.Result (Genuine.restricted (A.fixed a) K v w) 0 b)

def item (q : N.VectorPair) :=
  (localSolve (sample A a q.source) (sample A a q.target)).answer

theorem gather_items (q : N.VectorPair) (rs : List (A.labels.stabilizer a)) (hc : Covers K rs) :
    (Genuine.gather (A.fixed a) K (sample A a q.source) (sample A a q.target) rs hc
      (localSolve (sample A a q.source))).answer =
      GeneratorCoset.merge (rs.map fun g => Dispatch.Result.shift K.subtype g
        (item A a K localSolve (Coordinate.Chart.back q g.val))) := by
  unfold Genuine.gather Dispatch.Result.gather
  dsimp only
  rw [List.map_map]
  apply congrArg GeneratorCoset.merge
  apply List.map_congr_left
  intro g _
  change Dispatch.Result.shift K.subtype g
    (localSolve _ ((A.fixed a).act g⁻¹ (sample A a q.target))).answer = _
  rw [back_sample]
  rfl

end GenuineRow

end GI.LogSquared.Coordinates.Native
end
