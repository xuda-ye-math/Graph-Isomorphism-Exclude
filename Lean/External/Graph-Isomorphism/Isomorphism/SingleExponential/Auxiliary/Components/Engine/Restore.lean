module

public import GITheory.Auxiliary.SingleExponential.Components.Common.Unrefresh
public import Isomorphism.SingleExponential.Auxiliary.Components.Common.Output
public import Isomorphism.SingleExponential.Auxiliary.Refinement.Delivery

@[expose] public section

/-!
# Recalibration at the boundary of a comparison

The external frame supplies generator lifts. Recalibrate once, then
run all local computations on that same family. The inverse conversion
changes only the proof of the strict side restriction.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {α : Type} {Γ : Context α} {w : α → Site} {c : ℕ} {f : entries.Steps c}
    {d : ∀ i, Displayed (w i).x} {a : ∀ i, Part (w i)}

namespace Part

section

variable {w : Site} (a : Part w)

def calibrated : Part w where
  W := a.W
  raw := a.q.calibrate
  hm := a.hm
  room := a.room
  keeps := a.keeps.trans a.q.calibrated_goal.ge

theorem calibrated_proper (h : a.q.goal ≠ Set.univ) : a.calibrated.q.goal ≠ Set.univ :=
  fun e => h (a.q.calibrated_goal.symm.trans e)

def right (v : Reduction.R a.calibrated) : Reduction.R a :=
  undoRight (a.q.allowed a.q.P) (a.q.allowed a.q.R) v

def left (v : Reduction.L a.calibrated) : Reduction.L a :=
  undoLeft (a.q.allowed a.q.P) (a.q.allowed a.q.R) v

def restore : Reduction.Result a.calibrated c → Reduction.Result a c
  | .task t => .task t
  | .right v b => .right (a.right v) b
  | .left v b => .left (a.left v) b

end

theorem restored {z : ∀ i, Reduction.Result (a i).calibrated c}
    (h : Reduction.Delivered f Γ w (fun i => (a i).calibrated) z) :
    Reduction.Delivered f Γ w a (fun i => (a i).restore (z i)) := by
  intro Q split task right left
  apply h Q split
  · intro β g x e hx
    exact task g x (fun i => congrArg (a (g i)).restore (e i)) hx
  · intro β g v b e hv
    exact right g (fun i => (a (g i)).right (v i)) b
      (fun i => congrArg (a (g i)).restore (e i)) ⟨hv.basis,hv.shift,hv.lifts⟩
  · intro β g v b e hv
    exact left g (fun i => (a (g i)).left (v i)) b
      (fun i => congrArg (a (g i)).restore (e i)) ⟨hv.basis,hv.shift,hv.lifts⟩

theorem known (a : ∀ i, Part (w i)) (h : Input f Γ w d) (v : View Γ (fun i => (a i).q)) :
    Known Γ (fun i => (a i).calibrated.q) :=
  (presented a h.frame v).known

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
