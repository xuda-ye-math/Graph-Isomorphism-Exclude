module

public import Isomorphism.SingleExponential.Auxiliary.History.Inspect
public import GIReduce.Auxiliary.SingleExponential.History.Freeze
public import GIReduce.Auxiliary.Common.Driver

@[expose] public section

/-!
# A regular equation with ordered endpoints

Keep the regular representation and both original sides fixed
while the two rows of constraints and the target vary.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

structure Equation where
  p : ℕ
  [prime : Fact p.Prime]
  V : Type
  [vectors : AddCommGroup V]
  [space : Module (ZMod p) V]
  M : Type
  [ring : Ring M]
  [algebra : Algebra (ZMod p) M]
  G : Type
  H : Type
  [first : Group G]
  [second : Group H]
  A : Side (ZMod p) G V
  B : Side (ZMod p) H V
  R : Regular (ZMod p) V M
  n : ℕ
  t : ℕ
  f : R.Endpoint A n t
  g : R.flip.Endpoint B n t
  T : Set (G × H)

namespace Equation

attribute [instance] prime vectors space ring algebra first second

variable (k : Equation)

abbrev F := ZMod k.p
abbrev d := Basis.singleton (Fin 1) k.F
abbrev left : Port where
  p := k.p
  V := k.V
  M := k.M
  G := k.G
  A := k.A
  R := k.R
  n := k.n
  t := k.t
  f := k.f

abbrev right : Port where
  p := k.p
  V := k.V
  M := k.Mᵐᵒᵖ
  G := k.H
  A := k.B
  R := k.R.flip
  n := k.n
  t := k.t
  f := k.g

instance finiteM : Finite k.M := k.left.finiteM
instance finiteOp : Finite (RowEnd k.F k.V) := k.left.finiteOp

abbrev Left := Branch k.A k.R.x (Prod.fst '' k.T) k.n
abbrev Right := Branch k.B k.R.x (Prod.snd '' k.T) k.n
abbrev Bad := k.Left ⊕ k.Right
abbrev Current := GI.Auxiliary.SingleExponential.History.Current k.f k.g k.T
abbrev State := GI.Auxiliary.SingleExponential.History.State k.f k.g k.T
abbrev Answer := GI.Auxiliary.SingleExponential.History.Answer k.f k.g k.T
abbrev Ready := Record.Ready k.f k.g k.T
abbrev basic (C : Subalgebra k.F k.M) := Record k.f k.g k.T C

structure Request (k : Equation) where
  C : Subalgebra k.F k.M
  D : Subalgebra k.F k.M
  a : Rows C k.t
  b : Rows D k.t
  y : k.Mˣ
  z : k.Mˣ
  u : k.Mˣ
  exact : k.T = k.R.impose k.A k.B C D y z u

end Equation

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
