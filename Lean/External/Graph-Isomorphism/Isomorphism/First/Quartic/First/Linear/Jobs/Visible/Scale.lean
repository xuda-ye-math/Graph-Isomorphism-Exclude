module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Allowance

@[expose] public section

/-!
# Bounding each vector source at the invocation scale

For an initial comparison or probe the path to the label is already part
of the reached question. For a recursive child it is part of the child
record. The same bound therefore applies before testing either vector.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Visible

open GI.RAM GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k n : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (h : a.credit ≤ n)

include h

theorem comparison_fits (L : First a.R t hd k) (i : L.Label) (x y : L.Vector i)
    (path : L.reached (e := e) (.compare i x y)) :
    Jobs.Transport.Fits (comparison L i x y) (n ^ vectorPower t e) := by
  let A := L.task.comparisonInput L.frame L.equation.source.inside L.equation.live L.exact i
  let w : Question L.equation := .compare i x y
  have eq : A.profile = w.state :=
    L.task.comparison_profile L.frame L.equation.source.inside L.equation.live L.exact i
  exact fits a h _ A (L.task.comparison_bounds L.frame i L.scope.measure)
    (L.task.comparison_roots_bound L.frame L.equation.source.inside L.equation.live L.exact i
      L.scope.measure) (eq.symm ▸ path) x y

theorem probe_fits (L : First a.R t hd k) (i : L.Label) (path : L.reached (e := e) (.probe i)) :
    Jobs.Transport.Fits (probe L i) (n ^ vectorPower t e) := by
  let A := L.task.kernelInput L.frame L.equation.source.inside L.equation.live i
  let one := (1 : (GI.Abelian.Types.component i).operators)
  let w : Question L.equation := .probe i
  have eq : A.profile = w.state :=
    L.task.kernel_profile L.frame L.equation.source.inside L.equation.live i
  exact fits a h _ A (L.task.kernel_bounds L.frame i L.scope.measure)
    (L.task.kernel_roots_bound L.frame L.equation.source.inside L.equation.live i
      L.scope.measure) (eq.symm ▸ path) one one

theorem recursive_fits (c : GI.Faithful.Ordinary.Frame.Enumeration.Child a.R t e) :
    Jobs.Transport.Fits (recursive c) (n ^ vectorPower t e) :=
  fits a h c.frame c.problem c.bounded c.roots c.reached c.pair.source c.pair.target

end GI.Quartic.Large.Linear.Jobs.Visible
