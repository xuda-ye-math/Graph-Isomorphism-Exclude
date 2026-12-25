module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Expose

@[expose] public section

/-!
# The principal case from local head refinement and displayed chart cells
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion
open GI.Faithful.Ordinary.TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Affine.ChiefScan
open GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d}

private theorem Leaf.relay (w : α → Leaf) (tables : TableRAM.EnumerationComputes T Timing.work) (render : RendersAt)
    (ready : Ready Γ T (fun i => (w i).s)) (shown : ShownAt Γ (fun i => (w i).z))
    (A : ∀ i, (w i).s.Program (w i).z.M.Raw) (eq : ∀ i, (w i).query = A i)
    (hv : ∀ i, (w i).s.valid (A i)) :
    Plays Γ (fun i => (w i).s.trace (A i))
      (fun i => Solvable.reply (w i).z.u ((A i).run (w i).s.f)) := by
  rw [← funext eq] at hv ⊢
  exact Leaf.play w tables render ready shown hv

namespace Visit

variable (x : α → Visit) (y : ∀ i, (x i).t.frame.VectorPair)
    (ready : Ready Γ T (fun i => (x i).port))
    (record : Affine.Principal.Recorded Γ (M := fun i => (x i).t.frame)
      (fun i => (x i).u) (fun i => ((x i).D (y i)).last))

include ready record

theorem showLeaf (refines : Refines) (z : ∀ i, ((x i).D (y i)).last.child.VectorPair)
    (hl : Word Γ (fun i => Elimination.row ((x i).D (y i)).last.child.coords.tests (z i).source))
    (hr : Word Γ (fun i => Elimination.row ((x i).D (y i)).last.child.coords.tests (z i).target)) :
    ShownAt Γ (fun i => (x i).point (y i) (z i)) := by
  refine ⟨ready.degree,ready.scale,record.child,?_,hl,hr,?_⟩
  · exact survey record.child (fun i => (x i).view.child ((x i).D (y i)).last) refines
      (fun i => ((x i).D (y i)).series) (fun i => (x i).settled (y i))
  · obtain ⟨n,hn,price⟩ := ready.source
    refine ⟨n,hn,fun i => ?_⟩
    exact (GI.Faithful.Ordinary.Elementary.Completion.Ticket.active_weight
      (x i).q (x i).t ((x i).D (y i)).last ((x i).D (y i)).series (x i).main).trans
      (Nat.pow_le_pow_left (price i) _)

theorem handles (tables : TableRAM.EnumerationComputes T Timing.work) (refines : Refines) (render : RendersAt) :
    HandlesPairs Γ (fun i => (x i).board (y i)) := by
  intro β Δ e a he z hl hr hv
  have r := ready.pull e a he
  have shown := showLeaf (fun i => x (e i)) (fun i => y (e i)) r
    (record.pull e a he) refines z hl hr
  exact Leaf.relay (Γ := Δ) (fun i => (x (e i)).terminal (y (e i)) (z i)) tables render r
    shown (fun i => (x (e i)).leaf (y (e i)) (z i))
    (fun i => (x (e i)).terminal_eq (y (e i)) (z i)) hv

end Visit

theorem principal_of_render (tables : TableRAM.EnumerationComputes T Timing.work) (refines : Refines)
    (render : RendersAt) : PrincipalComputation T := by
  intro α Γ x y ready data
  have h := projection data (fun i => (x i).view) (fun i => (x i).input.2.1)
    (fun i => (y i).positive) refines
  exact ⟨h,Visit.handles x y ready h tables refines render⟩


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
