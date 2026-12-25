module

public import GIReduce.Auxiliary.SingleExponential.Operators.Paths.Uniform.Cost
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Cases
public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Solver

@[expose] public section

/-!
# The scalar table at the first failing uniform stage

Choose the least failing quadruple in the same numbering as the
breadth-first walk procedure. Only its orbit contributes rows.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

structure Task where
  p : ℕ
  [prime : Fact p.Prime]
  G : Type
  X : Type
  W : Type
  [group : Group G]
  [decG : DecidableEq G]
  [finiteX : Fintype X]
  [decX : DecidableEq X]
  [ring : Ring W]
  [algebra : Algebra (ZMod p) W]
  [finiteW : Finite W]
  q : Comparison p G X W
  hf : q.full
  he : q.individual
  bad : q.goal ≠ Set.univ
  same : StageUniform q hf he bad

attribute [instance] Task.prime Task.group Task.decG Task.finiteX Task.decX Task.ring
  Task.algebra Task.finiteW

namespace Task

variable (a : Task)

instance finiteG : Finite a.G := Finite.of_injective a.q.π a.q.inj

abbrev s := Fintype.card a.X
abbrev V := qVCount a.q
abbrev idx := qVNum a.q
abbrev w := a.q.witnesses a.he
abbrev N := qNet a.q a.hf a.he
abbrev D := qGuide a.q a.hf a.he
abbrev n := (qStage a.q a.hf a.he a.bad).val
abbrev Pair := Network.Guide.OptionPair a.N a.n
abbrev failed : ¬ a.D.Test a.q.gens a.n := qStage_failed a.q a.hf a.he a.bad
abbrev coherent : a.N.Coherent a.n := qStage_coherent a.q a.hf a.he a.bad

abbrev Quad := QuadSlot a.q.aBasis.2 a.q.bBasis.2
abbrev test := BadQuadSlot a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.n
abbrev slot : a.Quad :=
  firstBadQuadSlot a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.same a.failed
abbrev start : a.Pair :=
  firstBadOptionPair a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.same a.failed
abbrev deck := opDeck a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top
abbrev row : a.deck.Index → a.Pair :=
  opAt a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top

theorem discrepancy : FailsOptionPair a.N a.D a.q.gens a.start :=
  firstBadOptionPair_fails a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.same a.failed

def problem : SmallTable.Problem where
  G := a.G
  s := a.s
  u := a.q.u
  faithful := a.q.faithful
  gens := a.q.gens
  top := a.q.top
  t := scalarTableInput a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top
    a.q.u a.q.faithful a.coherent a.same
  bound := by
    dsimp only [scalarTableInput]
    exact scalarCell_short a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start a.q.top
      a.q.u a.q.faithful

def cut : Nonfull a.q.goal where
  answer := SmallTable.solver.run a.problem
  contains := (solutions_subset_scalarTableInput a.q.aBasis.2 a.q.bBasis.2 a.hf a.w
    a.q.gens a.start a.q.top a.q.u a.q.faithful a.coherent a.same).trans
      (SmallTable.solver.good a.problem).1.symm.subset
  proper := fun e => scalarTableInput_ne_univ_of_fails a.q.aBasis.2 a.q.bBasis.2 a.hf a.w
    a.q.gens a.start a.q.top a.q.u a.q.faithful a.coherent a.same a.discrepancy
      ((SmallTable.solver.good a.problem).1.symm.trans e)

end Task

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

abbrev Given (Γ : Context α) (a : α → Task) := Known Γ (fun i => (a i).q)

structure Shown (Γ : Context α) {a : α → Task} (x : ∀ i, (a i).Pair) : Prop where
  left : Num Γ (fun i => ((a i).idx.symm (x i).1.1).val)
  right : Num Γ (fun i => ((a i).idx.symm (x i).1.2).val)
  first : Num Γ (fun i => ((a i).idx.symm (x i).2.1.val).val)
  second : Num Γ (fun i => ((a i).idx.symm (x i).2.2.val).val)

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM
