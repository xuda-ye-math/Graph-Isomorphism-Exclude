module

public import Isomorphism.SingleExponential.Auxiliary.Components.Engine.Reduce

@[expose] public section

/-!
# Assembly of the component engine

The displayed path result controls a genuine machine branch. Each
leaf either issues the priced calls, returns a restriction, or displays
both the coefficient basis and the new section on the original list.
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
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

variable (k : Synchronize c) (hk : k.Renders) (S : SmallTable.Solver) (hc : 2 ≤ c)

include hk in
theorem reduced (v : Input f Γ w d) (h : ∀ i, (a i).Bounds)
    (u : Presented Γ (fun i => (a i).q))
    {z : ∀ i, PathAnswer (a i).q (w i).j.dimension}
    (t : PathAnswer.Physical Γ (fun i => (a i).q) z) :
    Reduction.Delivered f Γ w a
      (fun i => (a i).reduce k S hc (d i) (h i) (z i)) := by
  let Q := fun {β : Type} (g : β → α) =>
    Reduction.Delivered f (Γ.reindex g) (w ∘ g) (fun i => a (g i))
      (fun i => (a (g i)).reduce k S hc (d (g i)) (h (g i)) (z (g i)))
  apply t Q
  · intro β g P hp yes no
    exact Reduction.Delivered.branch P hp yes no
  · intro β g x e hx
    apply (stopped (a := fun i => a (g i)) (v.reindex g) x hx).congr
    intro i
    exact congrArg ((a (g i)).reduce k S hc (d (g i)) (h (g i))) (e i).symm
  · intro β g r A b e hv
    apply (tested k hk (v.reindex g) (a := fun i => a (g i))
      (fun i => h (g i)) A b hv).congr
    intro i
    exact congrArg ((a (g i)).reduce k S hc (d (g i)) (h (g i))) (e i).symm
  · intro β g x e hx
    exact Reduction.Delivered.task (fun i => (x i).task (d (g i)))
      (fun i => congrArg ((a (g i)).reduce k S hc (d (g i)) (h (g i))) (e i))
      (FixedCase.handles (a := fun i => a (g i)) x (v.reindex g) hx)
  · intro β g b p e hv
    exact Reduction.Delivered.task
      (fun i => ((b i).schedule (p i) hc).task (a (g i)) ((b i).finish S))
      (fun i => congrArg ((a (g i)).reduce k S hc (d (g i)) (h (g i))) (e i))
      (boarded S hc (v.reindex g) (fun i => a (g i)) b p hv (u.reindex g))

variable (p : Paths) (hp : p.Renders)

def process {w : Site} (d : Displayed w.x) (a : Part w) (h : a.Bounds) :
    Reduction.Result a c :=
  a.restore (a.calibrated.reduce k S hc d (h.calibrated a)
    (a.calibrated.detect p S (h.calibrated a)))

def engine : Reduction.Engine c :=
  fun _ d a x y z e v => a.process k S hc p d ⟨x,y,z,e,v⟩

include hp hk in
theorem renders : (engine k S hc p).Renders := by
  intro α Γ w d f a x y z e r v u
  let h := fun i => Bounds.mk (a := a i) (x i) (y i) (z i) (e i) (r i)
  let b := fun i => (h i).calibrated (a i)
  have t := known a v u
  have out := detected p hp S (a := fun i => (a i).calibrated) b t v.frame.budget
  exact restored (a := a) (reduced k hk S hc v (a := fun i => (a i).calibrated)
    b t.toPresented out)

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
