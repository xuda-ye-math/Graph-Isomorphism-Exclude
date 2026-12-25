module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.Bound.Enumeration.Scale
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Scene
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Reading the terminal threshold from the packet

Although the tariff changes with the degree, the two exponents of
the vector domain do not. The smaller parameter scale is computed
with the available work scale as a cap, so an unrestricted exponential
operation is unnecessary.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Endgame

open GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Model.Reduced.Installed
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Bound
open GI.Faithful.Ordinary.Frame.Enumeration.Model (seed)

theorem price {x : α → Jobs.Transport.Query} (h : Core.Input Γ x) :
    Num Γ (fun i => (Scales.mk (x i).d).P) :=
  Timing.request_visible h.degree h.five h.scale

theorem uniform_domain (u v : Raised.Plan) (k l : ℕ) :
    OrbitSolver.domain (plan u k) = OrbitSolver.domain (plan v l) := by
  simp only [OrbitSolver.domain,plan,Frame.Enumeration.ready,
    Frame.Enumeration.Coverage.plan,Frame.Enumeration.Coverage.install,Frame.Enumeration.Coverage.prepare,
    Frame.Mixed.prepare,Frame.Enumeration.Coverage.width,seed]

variable {T : Schedule} {x : α → Scene T}

theorem Input.size_of (h : Input Γ x) (p : Monomial)
    (eq : ∀ d, OrbitSolver.domain (T.tariff d) = p) :
    Num Γ (fun i => (x i).size) := by
  have hp := Cap.fixed_power (price h.core) p.param
  have hm := Cap.fixed_power h.core.data.measure p.size
  apply (Cap.fixed_power (hp.mul hm) 39).congr
  intro i
  unfold Scene.size vectorSize
  rw [eq]
  rfl

theorem Input.limit {x : α → Scene (actual main)} (h : Input Γ x) :
    Num Γ (fun i => (x i).size ^ 12) := by
  apply Cap.fixed_power
  exact h.size_of (OrbitSolver.domain (plan base 0)) (fun d =>
    uniform_domain (localPlan base 0 0 d) base 0 0)

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

