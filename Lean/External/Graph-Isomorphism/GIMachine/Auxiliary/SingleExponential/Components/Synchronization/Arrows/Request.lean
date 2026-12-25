module

public import GIMachine.Auxiliary.SingleExponential.Components.Comparison
public import GIMachine.Auxiliary.SingleExponential.Double.Job
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Bridge

@[expose] public section

/-!
# One field-fixed branch of a parent comparison

The caller fixes the subgroup, ordered generators and faithful action.
A request supplies the two-correction input on precisely those letters.
All dimensions are charged in prime coordinates.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Position.Batches GI.FiniteAlgebra Module

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Fintype X]
    [DecidableEq X] [Ring W] [Algebra (ZMod p) W]

structure Request (q : Comparison p G X W) (N : Subgroup G) (l : List N)
    (S : Set N) (m : ℕ) where
  F : Type
  [field : Field F]
  [decF : DecidableEq F]
  [extension : Algebra (ZMod p) F]
  k : ℕ
  e : Basis (Fin k) (ZMod p) F
  V : Type
  [add : AddCommGroup V]
  [space : Module F V]
  A : Type
  [aRing : Ring A]
  [aAlg : Algebra F A]
  [aCoeff : Module Aᵐᵒᵖ V]
  [aTower : IsScalarTower F Aᵐᵒᵖ V]
  B : Type
  [bRing : Ring B]
  [bAlg : Algebra F B]
  [bCoeff : Module Bᵐᵒᵖ V]
  [bTower : IsScalarTower F Bᵐᵒᵖ V]
  input : PairInput F N X V A B
  top : listGroup l = ⊤
  positive : 0 < input.n
  solutions : input.solutions = S
  width : input.n * k ≤ 2 ^ (batchExpD * Fintype.card X + batchExpD0) * m
  left : input.m * k ≤ (input.n * k)^2
  right : input.l * k ≤ (input.n * k)^2

namespace Request

attribute [instance] field decF extension add space aRing aAlg aCoeff aTower bRing bAlg bCoeff bTower

variable {q : Comparison p G X W} {N : Subgroup G} {l : List N} {S : Set N} {m : ℕ}
    (r : Request q N l S m) [DecidableEq N]

def job : Double.Job where
  p := p
  F := r.F
  k := r.k
  e := r.e
  G := N
  X := X
  V := r.V
  A := r.A
  B := r.B
  q := { r.input with
    letters := q.D
    action := q.π.comp N.subtype
    faithful := q.inj.comp N.subtype_injective
    gens := l
    top := r.top }
  positive := r.positive

theorem exact : r.job.q.solutions = S := r.solutions

theorem size : r.job.dimension ≤ 2 ^ (batchExpD * Fintype.card X + batchExpD0) * m := by
  rw [Double.Job.dimension_eq]
  exact r.width

theorem env : r.job.env = p := by
  apply Double.Job.effective
  · rw [Double.Job.dimension_eq]
    exact r.left
  · rw [Double.Job.dimension_eq]
    exact r.right

end Request

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
