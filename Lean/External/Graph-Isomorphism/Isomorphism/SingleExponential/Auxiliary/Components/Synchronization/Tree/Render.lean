module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Run
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Solver

@[expose] public section

/-!
# The synchronization procedure and its physical cost

The renderer follows the same linearization as the mathematical
procedure. Its only loop is the bounded iteration of the level
record. The final branch sees the original comparison as well as
the rows decoded from the last record.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Double.Site Double.Site.Prepared
open GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

variable {c : ℕ} (k : SmallFailed c largeLevelC) (m : ThinFailed c)

variable {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c}
    {d : ∀ i, Displayed (w i).x} {a : ∀ i, Part (w i)}
    (hk : k.Renders) (hm : m.Renders)
    (v : Double.Site.Input f Γ w d) (h : ∀ i, (a i).Bounds)

include hk hm v in
theorem linearScan_renders {r : Hand} (A : ∀ i, (a i).q.DemandAt r)
    (lin : ∀ i, (A i).Linear)
    (b : ∀ i, Tree.SquarePaid (A i) (Fintype.card (w i).j.X) (allowance (w i)))
    (hs : ∀ i, 1 ≤ Fintype.card (w i).j.X)
    (u : Listed Γ (fun i => (a i).q) r A) :
    Reduction.Delivered f Γ w a
      (fun i => (a i).linearScan k m (d i) (h i) (A i) (lin i) (b i) (hs i)) := by
  have hb : Num Γ (fun i => 2 ^ Fintype.card (w i).j.X) := v.frame.budget
  have l := Cursor.lastRead u hb hs lin
  let z := fun i => Cursor.start (a i).q (hs i) (lin i)
  exact atExit_renders k m hk hm v h A lin b hs (fun i => (z i).final)
    (fun i => (z i).stopped) u l (l.tested hb)

include hk hm v in
theorem afterLinear_renders {r : Hand} (A : ∀ i, (a i).q.DemandAt r)
    (b : ∀ i, (A i).Paid (w i).j.degree (allowance (w i)))
    (hs : ∀ i, 1 ≤ Fintype.card (w i).j.X)
    {z : ∀ i, (a i).q.LinearStep r (A i)}
    (t : LinearDispatched Γ (fun i => (a i).q) r A z) :
    Reduction.Delivered f Γ w a
      (fun i => (a i).afterLinear k m (d i) (h i) (A i) (b i) (hs i) (z i)) := by
  let Q := fun {β : Type} (g : β → α) =>
    Reduction.Delivered f (Γ.reindex g) (w ∘ g) (fun i => a (g i))
      (fun i => (a (g i)).afterLinear k m (d (g i)) (h (g i)) (A (g i))
        (b (g i)) (hs (g i)) (z (g i)))
  apply t Q
  · intro β g P hp yes no
    exact Reduction.Delivered.branch P hp yes no
  · intro β g x e hx
    apply (stopped (a := fun i => a (g i)) (v.reindex g) x hx).congr
    intro i
    exact congrArg ((a (g i)).afterLinear k m (d (g i)) (h (g i)) (A (g i))
      (b (g i)) (hs (g i))) (e i).symm
  · intro β g B lin count size e hB
    apply (linearScan_renders k m hk hm (v.reindex g) (a := fun i => a (g i))
      (fun i => h (g i)) B lin
      (fun i => Tree.SquarePaid.of_paid (b (g i)) (count i) (size i))
      (fun i => hs (g i)) hB).congr
    intro i
    exact congrArg ((a (g i)).afterLinear k m (d (g i)) (h (g i)) (A (g i))
      (b (g i)) (hs (g i))) (e i).symm

include hk hm in
theorem synchronize_renders : Synchronize.Renders (synchronize k m) := by
  intro α Γ w d f a h r A b fail v u
  exact afterLinear_renders k m hk hm v h A b
    (fun i => one_le_degree_of_not_successful (a i).q (A i) (fail i))
    (u.linearSolved v.frame.budget fail)

end GI.RAM.Auxiliary.SingleExponential.Components.Part
