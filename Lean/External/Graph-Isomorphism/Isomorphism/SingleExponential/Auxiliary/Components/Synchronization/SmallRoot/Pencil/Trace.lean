module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencil.Run
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencil.Present

@[expose] public section

/-!
# Physical observation of the moving-center branch
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part.SemisimpleCase

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open Double.Site Double.Site.Prepared
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Adaptive AnchorRAM First.Quartic.Inflation.Affine.Mixed


variable {C : ℕ} {α : Type} {Γ : Context α} {w : α → Site} {r : Hand}
    (x : ∀ i, SemisimpleCase C (w i) r)
    (h : Listed Γ (fun i => (x i).a.q) r (fun i => (x i).E))
    (budget : Num Γ (fun i => 2 ^ (w i).j.degree))
    (v : CoverRAM.Display Γ (fun i => (x i).a.q.u) (fun i => (x i).occurrences))

include h budget v

theorem situated : AnchorRAM.Moving.Situated Γ (f := fun i => (w i).x)
      (ρ := fun i => (x i).occurrences.action) (o := fun i => (x i).base)
      (fun i => (x i).occurrences.rep) (fun i => (x i).generators)
      (fun i => (x i).pencil.anchor) (fun i => (x i).pencil.v)
      (fun i => (x i).pencil.c) (fun i => (x i).initial) (fun i => (x i).final) where
  routes := v.routes (fun i => (x i).a.q.gens) (fun i => (x i).a.q.top) budget h.known.labels
  base := Num.const Γ 0
  reach i := (x i).level.reach
  anchor := (read_pencil x h budget v).presented
  source := by
    constructor
    intro β Δ e f j hj
    exact (evaluations (fun i => x (e i)) (h.weaken f) (budget.weaken f) (v.weaken f) j hj).1
  target := by
    constructor
    intro β Δ e f j hj
    exact (evaluations (fun i => x (e i)) (h.weaken f) (budget.weaken f) (v.weaken f) j hj).2
  one i := (x i).read_initial
  two i := (x i).read_final

theorem observed (masks : Word Γ (fun i => DomainWire.encode (x i).d)) :
    Moving.Observed Γ (fun i => (x i).a.q.u)
      (fun i => (x i).a.q.u.comp ((x i).occurrences.action.stabilizer (x i).base).subtype)
      (fun i => (x i).pencil.c) (fun i => (x i).outcome) :=
  (situated x h budget v).observed (fun i => (x i).proper) (fun i => (x i).d) masks

end GI.RAM.Auxiliary.SingleExponential.Components.Part.SemisimpleCase
