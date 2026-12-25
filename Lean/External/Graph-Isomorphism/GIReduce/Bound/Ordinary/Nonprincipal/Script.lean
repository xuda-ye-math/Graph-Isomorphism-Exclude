module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Nonprincipal.Automaton

@[expose] public section

/-!
# Direct preliminary script for an orbit equation

The chart has a faithful denotation on every input. The validity
of a previous trace enters only in the normalization hypothesis
needed for the final answer. The schedule and output compression
hold even on arbitrary intermediate replies.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Elementary
open GI.Abelian.Preliminary GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k e : ℕ} {j u : Internal d} {hd : 5 ≤ d} {p : Monomial}
    {R : Ordinary.Frame j} {F : Ordinary.Frame u}

namespace Payload

open GI.FiniteAlgebra.Transport

variable (y : Payload R p e hd k)

abbrev ChartGroup := ↥(y.task.OrbitCover y.frame y.seed)

abbrev presentation := y.task.orbitPresentation y.frame y.seed

abbrev denote := y.task.orbitInterpret y.frame y.seed y.live

def center := y.task.orbitCenter y.frame y.seed y.live

abbrev Service := ∀ s : GI.Abelian.Preliminary.Stage y.ChartGroup y.ChartGroup y.ChartGroup, s.Reply

def script : Query (@Stage.Reply y.ChartGroup y.ChartGroup y.ChartGroup) y.Reply :=
  y.task.orbitScript y.frame y.seed y.request

def finish (z : y.Reply) := Tables.shrink y.input z

theorem finish_compact (z : y.Reply) :
    Tables.Compact (y.task.orbitDegree y.frame y.seed) (y.finish z) :=
  Tables.shrink_compact y.input z

theorem schedule (f : y.Service) :
    Stage.Schedule (y.script.requests f) ∧ y.script.localCost f = 0 :=
  y.presentation.schedule y.presentation.computed y.request
    (y.task.orbitLifts y.frame y.seed y.request) f

theorem center_properties (models : GI.CFSG.Factors) :
    GI.Abelian.Preliminary.Cover.Chart.CenterBound y.center
      (y.task.orbitStructure y.frame y.seed y.live).top y.price :=
  y.task.orbitCenter_bound y.frame y.seed y.live y.equation.live models

def stageGood (s : GI.Abelian.Preliminary.Stage y.ChartGroup y.ChartGroup y.ChartGroup) : s.Reply → Prop :=
  Stage.Good y.denote y.center s

set_option maxHeartbeats 1200000 in
theorem correct (f : y.Service) (hf : ∀ s ∈ y.script.requests f, y.stageGood s (f s)) :
    y.Good (y.finish (y.script.run f)) := by
  intro hdirect
  refine ⟨?_,y.finish_compact _⟩
  have hspec := y.task.orbitScript_spec y.frame y.seed y.live y.request hdirect
  have he : answers (y.finish (y.script.run f)) = answers (y.script.run f) :=
    Tables.shrink_exact y.input _
  exact (congrArg (Set.image y.denote) he).trans (hspec.correct f hf)

end Payload
end GI.Faithful.Ordinary.OrbitSolver
