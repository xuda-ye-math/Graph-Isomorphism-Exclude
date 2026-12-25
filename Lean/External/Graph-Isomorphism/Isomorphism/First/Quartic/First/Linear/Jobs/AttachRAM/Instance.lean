module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Present

@[expose] public section

/-!
# Identifying the comparison and its callback

The synchronized presentation is used with the parent plan and its
actual short answers, so every child label refers to the original node.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

namespace Scene

variable (x : Scene)

variable (c : GeneratorCoset x.q.Top)

def comparison : Comparison where
  x := x.trial c
  t := x.q.t
  e := x.q.e
  j := x.q.j
  R := x.q.R
  k := x.k
  S := x.S
  rules := x.rules
  budget := x.budget
  large := x.large
  w := x.q.width
  hw := (x.q.roster x.gate).bounded x.q.rowView
  v := x.a.weights
  adm := x.a.admissible
  pos := x.a.positive
  X := extraJobs x.q.R x.q.t x.q.e x.hd x.k
  A := auxWire x.q.R x.q.t x.q.e x.hd x.k
  P := x.P
  f := x.f
  good := x.valid
  node := x.node
  reach := x.a.visible_reached
  hl := congrArg (fun z => z.label) x.a.visible_eq.symm
  localMass := x.small
  hm := rfl
  size := rfl
  gate := x.a.projectedGood (some c)
  full := fun hc => (x.q.roster x.gate).right_full x.q.rowView x.factors
    x.supported x.kernels x.q.diagonal x.q.child.frame.gens (x.q.completed c x.gate)
    (x.q.child.problem.restored_exact x.a.system x.a.base x.a.cells x.gate.1 c hc)
  normalized := fun _ => (x.q.roster x.gate).common x.q.rowView x.factors
    x.supported x.kernels x.q.diagonal x.q.child.frame.gens (x.q.completed c x.gate)
    x.q.child.frame.generated
    (x.q.child.problem.diagonal_onto x.a.system x.a.base x.q.child.pair)

abbrev compare := x.a.compare x.S x.budget x.large x.small x.go x.gate c

theorem comparison_eq : (x.comparison c).program = x.compare c := rfl

end Scene

end GI.Quartic.Large.Linear.Jobs.AttachRAM
