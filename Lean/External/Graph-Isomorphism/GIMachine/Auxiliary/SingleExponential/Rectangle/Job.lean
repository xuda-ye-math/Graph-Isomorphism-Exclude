module

public import GIMachine.Auxiliary.SingleExponential.Rectangle.Extension
public import GIMachine.Auxiliary.SingleExponential.Components.Entry

@[expose] public section

/-!
# A normalized fixed rectangle as a genuine two-correction job

The charged dimension is that of the rectangle. Both correction
algebras act faithfully there. The letters, their order, the true
movement group and its generator list are kept verbatim.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Rectangle
open GI.Position.Batches GI.FiniteAlgebra GI.Faithful Module MulOpposite

namespace Entry

variable (e : Entry)

theorem uPositive : 0 < e.uBasis.1 := by
  have h := Submodule.finrank_mono e.fixed.leU
  rw [finrank_eq_card_basis e.vBasis.2,finrank_eq_card_basis e.uBasis.2,
    Fintype.card_fin,Fintype.card_fin] at h
  exact e.positive.trans_le h

theorem lPositive : 0 < e.lBasis.1 := by
  have h := Submodule.finrank_mono e.fixed.leL
  rw [finrank_eq_card_basis e.vBasis.2,finrank_eq_card_basis e.lBasis.2,
    Fintype.card_fin,Fintype.card_fin] at h
  exact e.positive.trans_le h

abbrev reversed := e.bBasis.2.map (opLinearEquiv e.F)

def rightExt : Extension where
  p := e.p
  G := e.G
  T := e.U
  E := first e.fixed
  simple := e.simpleRight
  d := rangeBasis e.fixed.rightAct e.aBasis.2 e.uBasis.2
  b := e.uBasis
  positive := e.uPositive

def leftExt : Extension where
  p := e.p
  G := e.G
  T := e.L
  E := second e.fixed
  simple := e.simpleLeft
  d := rangeBasis e.fixed.leftAct e.reversed e.lBasis.2
  b := e.lBasis
  positive := e.lPositive

variable (hs : Forest.Series e.G)

def movement : Movement e.fixed := ⟨e.rightExt.signed hs,e.leftExt.signed hs⟩

abbrev postBasis := rangeBasis (post e.fixed) e.aBasis.2 e.vBasis.2
abbrev preBasis := rangeBasis (pre e.fixed) e.reversed e.vBasis.2

def job : Double.Job where
  p := e.p
  F := ZMod e.p
  k := 1
  e := Basis.singleton (Fin 1) (ZMod e.p)
  G := e.G
  X := e.X
  V := e.V
  A := A e.fixed
  B := B e.fixed
  q := {
    letters := e.D
    action := e.π
    faithful := e.inj
    gens := e.gens
    top := e.top
    P := (e.movement hs).pair
    m := e.postBasis.1
    n := e.vBasis.1
    l := e.preBasis.1
    a := e.postBasis.2
    b := e.vBasis.2
    c := e.preBasis.2
    source := e.x
    target := e.y }
  positive := e.positive

theorem job_solutions : (e.job hs).q.solutions = e.goal :=
  (e.movement hs).solutions _ _

theorem job_degree : (e.job hs).degree = e.degree := rfl

theorem job_dimension : (e.job hs).dimension = e.dimension := by
  rw [Double.Job.dimension_eq]
  exact Nat.mul_one _

theorem job_env : (e.job hs).env = e.p := by
  apply Double.Job.effective
  · rw [job_dimension,pow_two]
    exact (Nat.mul_one _).le.trans (range_size (post e.fixed) e.aBasis.2 e.vBasis.2)
  · rw [job_dimension,pow_two]
    exact (Nat.mul_one _).le.trans (range_size (pre e.fixed) e.reversed e.vBasis.2)

theorem job_listed : (e.job hs).listed = e.listed := rfl

end Entry

end GI.RAM.Auxiliary.SingleExponential.Components
