module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Nonprincipal.Growth
public import GIReduce.Bound.Ordinary.Nonprincipal.Address
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Controller

@[expose] public section

/-!
# Reached affine preliminary tasks

An address stores the mixed path ending at the actual orbit chart.
The parent is the current positive ordinary ticket, including when
the equation was produced by a temporary copy.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Elementary
open GI.Abelian.Preliminary GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k e : ℕ} {j u : Internal d} {hd : 5 ≤ d} {p : Monomial}
    {R : Ordinary.Frame j} {F : Ordinary.Frame u}
    {v : Internal d} {P : Ordinary.Frame v} {a b : ℕ}

namespace Payload

variable (y : Payload R p e hd k)

def state := y.task.orbitState y.frame y.seed

theorem step (models : GI.CFSG.Factors) (estimates : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (entry : P.Entry y.frame) : Label.Step y.tag P.taskLabel := by
  have h := y.equation.orbit_step y.inside models estimates y.seed y.live
  exact ⟨h.1,h.2.trans entry.potential⟩

theorem edge (models : GI.CFSG.Factors) (estimates : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (ord : Simple.ExceptionalOrder.{0} d a) (sparse : Simple.sparseExponent a 0 + 2 ≤ b)
    (entry : P.Entry y.frame) :
    Mixed.Edge d (Mixed.factor d b) (Mixed.ordinary P) y.state := by
  refine Mixed.Edge.expansion (x := Mixed.ordinary P) (y := y.state)
    (y.step models estimates entry) (by intro h; cases h) ?_ ?_ ?_
  · exact (y.task.orbit_local y.frame y.seed y.live y.equation.live
      y.equation.source.inside).trans entry.order
  · exact (y.task.top_size y.frame y.exact).trans entry.top
  exact y.task.orbit_growth y.frame y.seed y.live y.inside.1 y.inside.2 entry ord sparse

end Payload

structure Tracked (R : Ordinary.Frame j) (p : Monomial) (e b : ℕ) (hd : 5 ≤ d) (k : ℕ) where
  data : Payload R p e hd k
  reached : Mixed.Reached R b data.state

def tracked (R : Ordinary.Frame j) (p : Monomial) (e b : ℕ) (hd : 5 ≤ d) (k : ℕ) :
    Tariff.Auxiliary where
  Job := Tracked R p e b hd k
  Reply z := z.data.Reply
  Good z := z.data.Good
  label z := z.data.tag
  mass z := z.data.price
  positive z := z.data.positive

universe n i

variable {B : GI.Tasks.Branch.{n,i,0}} {z : B.Node}
    (L : (tracked R p e b hd k).Ports B z)
    (models : GI.CFSG.Factors) (estimates : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (ord : Simple.ExceptionalOrder.{0} d a) (sparse : Simple.sparseExponent a 0 + 2 ≤ b)
    (r : Mixed.Reached R b (Mixed.ordinary P))
    (hz : B.label z = P.taskLabel) (entry : P.Entry F)
    (he : F.Exact) (scope : R.Raised F p e)

def trackedPorts (x : F.Equation hd k) : x.AllSeedPorts B z := by
  intro w hn hx q hq
  let y : Payload R p e hd k := ⟨u,F,he,scope,x,hx,w,hn,⟨q,hq⟩⟩
  have h := y.edge models estimates ord sparse entry
  let t : Tracked R p e b hd k := ⟨y,.extend r h⟩
  exact L t y.price le_rfl (hz.symm ▸ h.step)

end GI.Faithful.Ordinary.OrbitSolver
