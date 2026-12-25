module

public import Isomorphism.SingleExponential.Auxiliary.Double.History
public import Isomorphism.SingleExponential.Auxiliary.Site.Front

@[expose] public section

/-!
# Entering a spanning history

No history is created on the terminal branches or on a proper
projection. A successful projection supplies a balanced initial
record, with the two masks and the original normalized frame.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest

variable {c : ℕ}

abbrev Continuation (c : ℕ) :=
  ∀ w : Site, Displayed w.x → w.Prepared → w.Task c

namespace Continuation

variable (k : Continuation c)

def program : Program c := fun w d => (w.start d).resolve (k w d)

def Renders : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {f : Components.entries.Steps c} (t : ∀ i, (w i).Prepared), Input f Γ w d →
    (∀ i, (w i).start (d i) = .done (t i)) → Prepared.Visible Γ w t →
    Handles f Γ w (fun i => k (w i) (d i) (t i))

theorem renders (hk : Renders k) : k.program.Renders := by
  intro α Γ w d f v seen todo cut log
  apply v.site.by_start d v.masks
  · intro β e r eq hr
    have h : Handles f (Γ.reindex e) (w ∘ e) (fun i => k.program (w (e i)) (d (e i))) := by
      apply Components.congr (handlesTerminal (w := w ∘ e) f r hr)
      intro i
      exact congrArg (fun z => (Progress.resolve (k (w (e i)) (d (e i))) z).val) (eq i).symm
    exact h (seen ∘ e) (todo ∘ e) (fun i => cut (e i)) (log.reindex e)
  · intro β e p eq hp
    have h : Handles f (Γ.reindex e) (w ∘ e) (fun i => k.program (w (e i)) (d (e i))) := by
      apply Components.congr (hp.handles f)
      intro i
      exact congrArg (fun z => (Progress.resolve (k (w (e i)) (d (e i))) z).val) (eq i).symm
    exact h (seen ∘ e) (todo ∘ e) (fun i => cut (e i)) (log.reindex e)
  · intro β e t eq ht
    have h : Handles f (Γ.reindex e) (w ∘ e) (fun i => k.program (w (e i)) (d (e i))) := by
      apply Components.congr (hk t (v.reindex e) eq ht)
      intro i
      exact congrArg (fun z => (Progress.resolve (k (w (e i)) (d (e i))) z).val) (eq i).symm
    exact h (seen ∘ e) (todo ∘ e) (fun i => cut (e i)) (log.reindex e)

theorem physical (hk : Renders k) : Physical k.program.routine.solver :=
  k.program.physical (k.renders hk)

end Continuation
end GI.RAM.Auxiliary.SingleExponential.Double.Site
