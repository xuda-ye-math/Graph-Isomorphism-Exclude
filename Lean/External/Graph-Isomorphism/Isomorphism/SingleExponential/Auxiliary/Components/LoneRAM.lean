module

public import Isomorphism.SingleExponential.Auxiliary.Components.Lone

@[expose] public section

/-!
# Replaying the singleton restriction

The masks on the current labels remain valid. The returning tag
cannot signal a full comparison, so the compressed coset alone
suffices to implement the conversion.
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

namespace Lone

variable {α : Type} {Γ : Context α} {w : α → Site} {c : ℕ} {f : entries.Steps c}
    (a : ∀ i, Lone (w i)) (d : ∀ i, Displayed (w i).x)

theorem handles
    (v : Visible (entries.encoding f) Γ (fun i => entries.ordinary (w i).j (w i).x))
    (masks : Word Γ (fun i => DomainWire.encode (d i)))
    (h : Read Γ (fun i => (a i).e)) :
    HandlesInstruction (entries.encoding f) Γ (fun i => entries.ordinary (w i).j (w i).x)
      (fun i => (a i).instruction (d i)) := by
  have u := h.job v.degree (fun i => (a i).series (d i))
  have childView := entries.arrive f (fun i => (a i).job (d i))
    (fun i => (a i).frame (d i)) u v.degree v.budget v.forest
    (fun _ => rfl) (fun _ => rfl)
  apply HandlesInstruction.smaller (entries.encoding f)
    (fun i => entries.ordinary (w i).j (w i).x)
    (fun i => (a i).child (d i)) (fun i => (a i).display (d i))
    (fun i => (a i).inherited (d i)) (fun i => (a i).smaller (d i))
    (fun i => (a i).recover (d i))
  · exact childView.restrict _ (masks.congr (fun i =>
      (Relay.masks (w i).x _ _ _ _ (d i)).symm))
  intro β e raw
  let y := fun i => (a (e i)).child (d (e i))
  let r := fun i => (entries.contract f).ruling (y i) ((a (e i)).display (d (e i)))
  have body := (Replay.payload raw).congr (fun i =>
    (congrArg Replay.body (Relay.verdict_eq (y i) (r i))).trans (Relay.body (y i).frame (r i)))
  have z := Return.restore (p := fun i => (w (e i)).j.charged) (fun i => (w (e i)).x)
    (fun i => (a (e i)).answer (d (e i)) (r i))
    (v.degree.reindex e) (v.coset.reindex e) body
  exact z.congr (fun i => (Relay.verdict_eq (entries.ordinary (w (e i)).j (w (e i)).x)
    ((a (e i)).recover (d (e i)) (r i))).symm)

end Lone
end GI.RAM.Auxiliary.SingleExponential.Components
