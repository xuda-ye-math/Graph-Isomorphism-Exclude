module

public import GIReduce.LogSquared.Coordinates.Input
public import GIReduce.LogSquared.Coordinates.Stationary

@[expose] public section

/-!
# Refined coordinate matching at a homogeneous leaf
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
    [DecidableEq F] (D : Decomposition (FourthPower.change F N.powerBase.representation))
    (S : D.fourth.Scheme) (R : SlotData D) (x : N.VectorPair)
    (hs : N.action.Simple) (hn : 0 < N.dimension)

omit [DecidableEq F] in
include hs hn in
theorem positive (F : Type) [Field F] [Algebra N.powerBase.K F] :
    0 < finrank F (TensorProduct N.powerBase.K F N.V) := by
  rw [finrank_baseChange,N.powerBase_dimension (N.commutant_field hs hn)]
  exact N.action.weight_pos (N.commutant_field hs hn)

abbrev family : GI.Vector.Coordinates.Family (N.actionOver F) :=
  R.result S (positive hs hn F)

theorem rows (small : D.Small S) :
    Fintype.card (family D S R hs hn).I ≤ N.dimension^(132+widthPower) := by
  have he := (R.estimate S (positive hs hn F) small).1
  rw [finrank_baseChange] at he
  exact he.trans (Nat.pow_le_pow_left N.powerBase.dim_le _)

variable [DecidableEq P] {b : ℕ} (L : Local (family D S R hs hn) b)

theorem leaf (small : D.Small S) :
    let A := family D S R hs hn
    let t := input A x L
    t.rows ≤ N.dimension^(132+widthPower) ∧
    entryWork A x L ≤ N.dimension^((132+widthPower)*2) * b ∧
    ∀ a, t.Good (Fintype.card P) a → x.Good (Coordinate.finish hs x a) :=
  ⟨rows D S R hs hn small,work _ _ _ _ _ (rows D S R hs hn small),
    correct _ _ _ hs⟩

end MatchTable
end

end GI.LogSquared.Coordinates

