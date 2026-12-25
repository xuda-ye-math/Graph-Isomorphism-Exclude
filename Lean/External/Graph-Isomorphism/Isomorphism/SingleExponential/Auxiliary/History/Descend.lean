module

public import Isomorphism.SingleExponential.Auxiliary.History.Dispatch
public import Isomorphism.SingleExponential.Auxiliary.History.Obstacle

@[expose] public section

/-!
# Dispatching the cut supplied by a residue obstruction

The caller supplies the quotient map and the two actual lists in
the quotient coordinates. The restart is the one computed by
the common descent procedure on their linear preimages.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular
attribute [local instance] GI.Auxiliary.Projection.Common.finite

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {w : α → Site} {t : ∀ i, (w i).Prepared}
    (h : Visible Γ w t) (r : ∀ i, (t i).Ready)
    (packet : Word Γ (fun i => (t i).packet (r i)))
include h packet

theorem chart :
    HistoryRAM.Chart Γ (fun i => (t i).equation) (fun i => (t i).current (r i)) :=
  ⟨h.algebra,(Stored.read (w := w) (t := t) (u := fun i => (r i).2.val) packet).rows⟩

variable (o : ∀ i, (t i).equation.Obstacle ((t i).current (r i)))
    (d : HistoryRAM.Exposed Γ (fun i => (t i).equation) (fun i => (t i).current (r i)) o)
include d

theorem descend : Routed Γ w t (fun i => (t i).current (r i)) (fun i => (o i).result) := by
  have b := h.chart r packet
  have z : Forced Γ w t (fun i => (t i).current (r i)) (fun i => (o i).cut) :=
    ⟨h,Stored.read packet,d.firstRows b,d.secondRows b⟩
  exact Eq.mp (congrArg (Routed Γ w t (fun i => (t i).current (r i)))
    (funext fun i => (o i).exact)) z.routed

theorem dispatch_cut {c : ℕ} (f : Components.entries.Steps c)
    {v : ∀ i, (t i).Visit ((w i).Task c)}
    (eq : ∀ i, v i (r i) = .inr (o i).result) :
    Dispatch f Γ w t v r :=
  (h.descend r packet o d).dispatch f packet eq

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
