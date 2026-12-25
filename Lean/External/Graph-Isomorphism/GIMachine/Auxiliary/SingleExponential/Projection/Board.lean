module

public import GIReduce.Auxiliary.SingleExponential.Projection.Passed
public import GIReduce.Auxiliary.Projection.Run

@[expose] public section

/-!
# A prime-field independent projection calculation

Only matrices of the two given ordered generator lists are examined.
The ambient groups need no enumeration, faithful numbering, or
decidable equality in this part of the calculation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected

structure Board where
  p : ℕ
  [prime : Fact p.Prime]
  G : Type
  H : Type
  [groupG : Group G]
  [groupH : Group H]
  V : Type
  [vectors : AddCommGroup V]
  [space : Module (ZMod p) V]
  n : ℕ
  b : Basis (Fin n) (ZMod p) V
  A : Side (ZMod p) G V
  B : Side (ZMod p) H V
  a : IndexedBasis (ZMod p) A.coeff
  c : IndexedBasis (ZMod p) B.coeff
  l : List G
  r : List H
  hl : listGroup l = ⊤
  hr : listGroup r = ⊤
  cross : Cross A.operators B.operators
  x : V
  y : V

namespace Board

attribute [instance] prime groupG groupH vectors space

variable (q : Board)

abbrev F := ZMod q.p
abbrev M := RowEnd q.F q.V
abbrev d := Basis.singleton (Fin 1) q.F

instance based : Module.Finite q.F q.V := Module.Finite.of_basis q.b
instance finite : Finite q.V := Module.finite_of_finite q.F
instance finiteM : Finite q.M := row_finite _ _

def flip : Board where
  p := q.p
  G := q.H
  H := q.G
  V := q.V
  n := q.n
  b := q.b
  A := q.B
  B := q.A
  a := q.c
  c := q.a
  l := q.r
  r := q.l
  hl := q.hr
  hr := q.hl
  cross := q.cross.symm
  x := q.x
  y := q.y

abbrev operators := q.l.map fun g => (q.A.action g).val

abbrev StageAt := Stage q.A.operators q.B.operators q.x
abbrev Current := State q.A q.B q.x q.y q.l q.r q.n
abbrev Report := Outcome q.A q.B q.x q.y q.l q.r q.n
abbrev Left := Branch q.A q.x (Prod.fst '' q.A.solutions q.B q.x q.y) q.n
abbrev Right := Branch q.B q.x (Prod.snd '' q.A.solutions q.B q.x q.y) q.n
abbrev Stable := Common q.A q.B q.x q.y q.l q.r q.n

abbrev first (R : q.Current) := R.records.left.algebra q.b q.a.2
abbrev second (R : q.Current) := R.records.right.algebra q.b q.c.2

abbrev test (S : q.StageAt) (e : IndexedBasis q.F S.E) (y : q.V) (g : q.G) :=
  Side.firstUnit q.d q.b q.A q.a.2 e.2 q.x y g

abbrev passed (S : q.StageAt) (e : IndexedBasis q.F S.E) (y : q.V) :=
  ok (S := S) q.d q.b q.a.2 e.2 y q.l

abbrev trial (S : q.StageAt) (e : IndexedBasis q.F S.E) (y : q.V) :=
  Stage.trial (S := S) q.d q.b q.a.2 e.2 y q.l q.hl

abbrev initial : q.Current := State.initial q.cross q.x q.y q.b q.hl q.hr
abbrev project : q.Report := (GI.Auxiliary.Projection.project (A := q.A) (B := q.B)
  q.d q.b q.a.2 q.c.2 q.hl q.hr q.cross q.x q.y).1

end Board

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
