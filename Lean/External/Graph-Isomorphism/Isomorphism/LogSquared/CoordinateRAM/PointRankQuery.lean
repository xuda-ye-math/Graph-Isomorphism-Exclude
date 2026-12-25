module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankZero
public import Isomorphism.LogSquared.CoordinateRAM.PointStackCost

@[expose] public section

/-! # Describe a single comparison by its field, chart, two frames and actual output action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

structure Query where
  a : PointBoard
  [types : Fintype a.I]
  [prime : Fact a.p.Prime]
  r : ℕ
  layout : LinearLayout a.A a.w a.u r a.p
  F : Type
  V : Type
  [field : Field F]
  [finite : Finite F]
  [algebra : Algebra (ZMod a.p) F]
  [add : AddCommGroup V]
  [moduleV : Module F V]
  model : LineModel a.A F V
  n : ℕ
  e : ℕ
  b : Basis (Fin n) F V
  c : Basis (Fin e) (ZMod a.p) F
  k : ℕ
  le : k ≤ n
  left : Stack.Rows F V k
  right : Stack.Rows F V k
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  main : CFSG
  covers : CoverFacts
  polar : PolarFacts

namespace Query
attribute [instance] types prime field finite algebra add moduleV
variable (q : Query)

abbrev Z := ZMod q.a.p
abbrev base : Module q.Z q.V := Module.compHom _ (algebraMap q.Z q.F)
attribute [local instance] base
abbrev extension : IsScalarTower q.Z q.F q.V := IsScalarTower.of_compHom _ _ _
attribute [local instance] extension
abbrev tape := Coordinates.fromBasis (ExtensionRows.tower q.c q.b)
abbrev vector := Elimination.row q.tape.tests
abbrev frame (v : Stack.Rows q.F q.V q.k) := Elimination.rows q.tape.tests (columns v)
abbrev call := rowJob q.a.D q.layout q.model q.b q.left q.right
abbrev reply := compareRows q.a.D q.layout q.model q.b q.left q.right q.main q.covers q.polar
abbrev output := Solvable.reply (action q.a) q.reply.answer
abbrev cost := compareRowsCost q.a.D q.layout q.model q.b q.left q.right q.main q.covers q.polar

theorem zeroAnswer (e : q.k = 0) :
    q.output = Solvable.reply (action q.a) (GI.Tables.Subset.whole (heavySeeds q.a.D).entries) := by
  apply congrArg (Solvable.reply (action q.a))
  unfold reply
  rw [compareRows_zero _ _ _ _ _ _ _ _ _ e]
  exact zero (heavyFamily q.a.D q.layout) q.call
    (row_solvable q.a.D q.layout q.model q.b q.left q.right)
    q.main q.covers q.polar (by rw [e,zero_mul,mul_zero])

end Query

end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
