module

public import Isomorphism.SingleExponential.Auxiliary.Components.Orbit
public import Isomorphism.SingleExponential.Auxiliary.Components.Failed

@[expose] public section

/-!
# Replaying a failed orbit from a single address

The only local inputs beyond the comparison are the two displayed
idempotents witnessing a failed test. All remaining rows, lifts and
generators are computed before the table solver is used.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Adaptive First.Quartic.Inflation Affine.Mixed GI.Position.BudgetTest
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

namespace Part

variable {w : Site} (a : Part w)

def failed (z : a.q.Address) (hz : a.q.Failed (a.q.ordered z)) : Failed w :=
  ⟨a,a.q.ordered z,hz⟩

section

variable {α : Type} {Γ : Context α} {w : α → Site} {c : ℕ} {f : entries.Steps c}
    (a : ∀ i, Part (w i)) (d : ∀ i, Displayed (w i).x)
    (strict : ∀ i, (a i).q.dimension < (w i).j.dimension)
    (z : ∀ i, (a i).q.Address) (hz : ∀ i, (a i).q.Failed ((a i).q.ordered (z i)))

theorem handles (S : SmallTable.Solver) (hc : 2 ≤ c)
    (v : Visible (entries.encoding f) Γ (fun i => entries.ordinary (w i).j (w i).x))
    (masks : Word Γ (fun i => DomainWire.encode (d i)))
    (h : View Γ (fun i => (a i).q)) (u : Marked Γ (fun i => (a i).q) z) :
    HandlesInstruction (entries.encoding f) Γ (fun i => entries.ordinary (w i).j (w i).x)
      (fun i => ((a i).failed (z i) (hz i)).instruction (d i) (strict i) S hc) :=
  Failed.handles (fun i => (a i).failed (z i) (hz i)) d strict S hc v masks h
    ((Part.presented a v h).chart u)

end
end Part
end GI.RAM.Auxiliary.SingleExponential.Components
