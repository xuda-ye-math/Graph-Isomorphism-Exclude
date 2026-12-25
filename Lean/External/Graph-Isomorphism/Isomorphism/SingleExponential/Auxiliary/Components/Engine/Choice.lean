module

public import Isomorphism.SingleExponential.Auxiliary.Components.Engine.Restore
public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Route

@[expose] public section

/-!
# Three observable comparison outcomes

A non-full answer is returned in the original frame. A successful
family yields a strict right or left side with a new coefficient basis.
The residual dimension budget is one below the parent charge.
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

section

variable {w : Site} (a : Part w)

structure Bounds : Prop where
  space : a.q.dimension < w.j.dimension
  first : a.q.aBasis.1 < w.j.dimension
  second : a.q.bBasis.1 < w.j.dimension
  proper : a.q.goal ≠ Set.univ
  individual : a.q.individual

abbrev allowance (w : Site) := w.j.dimension - 1

theorem Bounds.capacity (b : a.Bounds) : a.q.Capacity (allowance w) :=
  ⟨Nat.le_sub_one_of_lt b.space,Nat.le_sub_one_of_lt b.first,Nat.le_sub_one_of_lt b.second⟩

theorem Bounds.calibrated (b : a.Bounds) : a.calibrated.Bounds :=
  ⟨b.space,b.first,b.second,a.calibrated_proper b.proper,a.q.calibrated_individual b.individual⟩

abbrev Choice := a.q.Selection (allowance w)

def stop (x : Nonfull a.q.goal) : Reduction.Result a c :=
  .task (w.terminal (returnTo w.x (x.weaken a.keeps)))

variable {r : Hand} (A : a.q.DemandAt r)

def success (s : Common.Successful A.rules a.q.gens) : Reduction.Result a c := by
  cases r
  · exact .right (Demand.right (A := A) (s.finish (a.q.sideBasis .right).2 a.q.top))
      (standardBasis a.q.ambient.2 (Common.algebra A.rules).toSubmodule)
  · exact .left (Demand.left (A := A) (s.finish (a.q.sideBasis .left).2 a.q.top))
      (standardBasis a.q.ambient.2 (Common.algebra A.rules).toSubmodule)

end

theorem stopped (v : Input f Γ w d) (x : ∀ i, Nonfull (a i).q.goal)
    (hx : Word Γ (fun i => Solvable.reply (a i).q.u (x i).answer)) :
    Reduction.Delivered f Γ w a (fun i => (a i).stop (x i)) := by
  let r := fun i => (x i).weaken (a i).keeps
  have h := Return.restore (p := fun i => (w i).j.charged) (fun i => (w i).x)
    r v.frame.degree v.frame.coset hx
  refine Reduction.Delivered.task (fun i => (w i).terminal (returnTo (w i).x (r i)))
    (fun _ => rfl) (handlesTerminal f _ ?_)
  exact h.congr fun i => (Relay.verdict_eq (w i).node (returnTo (w i).x (r i))).symm

theorem succeeded {r : Hand} {A : ∀ i, (a i).q.DemandAt r}
    (v : Listed Γ (fun i => (a i).q) r A)
    (s : ∀ i, Common.Successful (A i).rules (a i).q.gens) :
    Reduction.Delivered f Γ w a (fun i => (a i).success (A i) (s i)) := by
  cases r
  · exact Reduction.Delivered.right _ _ (fun _ => rfl) (v.right s)
  · exact Reduction.Delivered.left _ _ (fun _ => rfl) (v.left s)

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
