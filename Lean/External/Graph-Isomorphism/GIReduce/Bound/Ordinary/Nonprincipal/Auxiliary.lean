module

public import GIReduce.Bound.Ordinary.Nonprincipal.Sum
public import GIReduce.Bound.Ordinary.Nonprincipal.Equation
public import GIReduce.Bound.Ordinary.Nonprincipal.Mask

@[expose] public section

/-!
# The preliminary task at the end of a nonprincipal equation

The payload retains the actual request, its length bounds and the
scope of the frame where the equation was produced. A successful
preceding dialogue proves normalization. The schedule and size
bounds of this child use only its unconditional input data.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Elementary
open GI.Abelian.Preliminary GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k e : ℕ} {j u : Internal d} {hd : 5 ≤ d} {p : Monomial}
    {R : Ordinary.Frame j} {F : Ordinary.Frame u}

def Bounded (x : F.Equation hd k) (w : x.source.request.task.leaf.job.Seed) :=
  {y : x.source.request.task.OrbitQuestion F w // x.source.request.task.OrbitFits F w y}

structure PayloadOver (R : Ordinary.Frame j) (p : Monomial) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (D : ∀ {v : Internal d} {H : Ordinary.Frame v} (x : H.Equation hd k),
      x.source.request.task.leaf.job.Seed → Type) where
  base : Internal d
  frame : Ordinary.Frame base
  exact : frame.Exact
  scope : R.Raised frame p e
  equation : frame.Equation hd k
  inside : equation.Inside
  seed : equation.source.request.task.leaf.job.Seed
  live : ¬ Principal equation.source.request.task.leaf.frame.action
    equation.source.request.task.leaf.job.f
  question : D equation seed

abbrev Payload (R : Ordinary.Frame j) (p : Monomial) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  PayloadOver R p e hd k Bounded

namespace Payload

variable (y : Payload R p e hd k)

abbrev task := y.equation.source.request.task

abbrev request := y.question.val

theorem bounded : y.task.OrbitFits y.frame y.seed y.request := y.question.property

abbrev Reply := y.request.Reply

def Good (b : y.Reply) := y.task.OrbitDirect y.frame y.seed y.live y.request →
  y.task.OrbitGood y.frame y.seed y.live y.request b

def tag := label (y.task.OrbitFamily y.frame y.seed)

def price := y.task.orbitMass y.frame y.seed

theorem positive : (1:ℝ) ≤ y.price := by
  exact_mod_cast y.task.orbitMass_pos y.frame y.seed y.live y.equation.live

def input := y.task.orbitChartInput y.frame y.seed y.live y.exact

theorem packet {a : ℕ} (h : Simple.ExceptionalAut.{0} d a) :
    let n := ((extent a).substitute p).eval (Scales.mk d).P j.measure
    y.task.orbitDegree y.frame y.seed ≤ n ∧ y.input.gens.length ≤ n^3 ∧
      y.request.first.length ≤ n^8 ∧ y.request.second.generators.length ≤ n^7 := by
  rw [Monomial.substitute_eval]
  exact y.task.orbit_chart_packet y.frame y.seed y.live y.exact y.request y.bounded
    ((y.task.orbitCount_width y.frame y.seed y.live h).trans
      ((extent a).mono_size _ y.scope.measure))

end Payload

def auxiliary (R : Ordinary.Frame j) (p : Monomial) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :
    Tariff.Auxiliary where
  Job := Payload R p e hd k
  Reply := Payload.Reply
  Good := Payload.Good
  label := Payload.tag
  mass y := y.price
  positive := Payload.positive

end GI.Faithful.Ordinary.OrbitSolver
