module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Response

@[expose] public section

/-!
# Compactness at each vector port

For the two linear ports the correctness predicate explicitly
includes compactness on the numbered cover. For a recursive pair it
includes the same bound stated using the cardinality of the point
type. Neither argument needs an ancestor to have visited this job.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Visible.Limits

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

abbrev answerBound (t : Raised.Plan) (e N : ℕ) := output (vectorPower t e) (ChartRAM.chartPower t) N

variable (hn : a.credit ≤ N)

include hn

theorem comparison_short (L : First a.R t hd k) (i : L.Label) (x y : L.Vector i)
    (h : L.reached (e := e) (.compare i x y)) :
    Short a (answerBound t e N) (atFirst L (.compare i x y) h) := by
  let z := atFirst L (.compare i x y) h
  have compact : Tables.Compact (comparison L i x y).n ((a.P.execute (.inr z)).run a.f) :=
    (a.correct (.inr z)).2
  exact vector_size (v := ChartRAM.chartPower t) (comparison L i x y)
    (comparison_fits a hn L i x y h) _ compact

theorem probe_short (L : First a.R t hd k) (i : L.Label)
    (h : L.reached (e := e) (.probe i)) :
    Short a (answerBound t e N) (atFirst L (.probe i) h) := by
  let z := atFirst L (.probe i) h
  have compact : Tables.Compact (probe L i).n ((a.P.execute (.inr z)).run a.f) :=
    (a.correct (.inr z)).2
  exact vector_size (v := ChartRAM.chartPower t) (probe L i)
    (probe_fits a hn L i h) _ compact

theorem recursive_short (c : GI.Faithful.Ordinary.Frame.Enumeration.Child a.R t e) :
    Short a (answerBound t e N) (.inr (.inl c)) := by
  let z : a.X.Job := .inr (.inl c)
  have good : c.pair.Good ((a.P.execute (.inr z)).run a.f) := a.correct (.inr z)
  exact child_size (v := ChartRAM.chartPower t) (recursive c) (recursive_fits a hn c) _ good.2

end GI.Quartic.Large.Linear.Jobs.Visible.Limits

