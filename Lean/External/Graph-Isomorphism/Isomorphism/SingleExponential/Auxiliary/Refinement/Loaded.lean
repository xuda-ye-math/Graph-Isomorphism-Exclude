module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Arena
public import Isomorphism.SingleExponential.Auxiliary.Refinement.Updates

@[expose] public section

/-!
# Static and changing inputs to the comparison loop
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Refinement

namespace Reduction

open RefinementRAM

structure AtArena {α : Type} {c : ℕ} (f : Components.entries.Steps c) (Γ : Context α)
    (w : α → Site) (d : ∀ i, Displayed (w i).x) (t : ∀ i, (w i).Prepared)
    (r : ∀ i, (t i).Ready) {P : α → Prop} (a : ∀ i, Arena (t i) (r i) (P i)) : Prop where
  record : AtRecord f Γ w d t r
  base : Static Γ (fun i => (a i).B)
  expose : ∀ {β : Type} {Δ : Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ u : ∀ i, Cut (ZMod (w (g i)).j.p) (a (g i)).Z,
      Rows Δ (fun i => (a (g i)).B.residue) u →
      HistoryRAM.Exposed Δ (fun i => (t (g i)).equation)
        (fun i => (t (g i)).current (r (g i))) (fun i => (a (g i)).cut (u i))

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
    {P : α → Prop} {a : ∀ i, Arena (t i) (r i) (P i)}
    {s : ∀ i, (a i).States}

abbrev Loaded (Γ : Context α) (w : α → Site) {t : ∀ i, (w i).Prepared}
    {r : ∀ i, (t i).Ready} {P : α → Prop} {a : ∀ i, Arena (t i) (r i) (P i)}
    (s : ∀ i, (a i).States) : Prop :=
  Current Γ (fun i => (w i).x.localList) s

namespace AtArena

variable (h : AtArena f Γ w d t r a)
include h

theorem weaken {g : β → α} (e : Inclusion Γ Δ g) :
    AtArena f Δ (w ∘ g) (fun i => d (g i)) (fun i => t (g i)) (fun i => r (g i))
      (fun i => a (g i)) where
  record := h.record.weaken e
  base := h.base.weaken e
  expose := by
    intro ι Ω k j u hu
    exact h.expose (g := g ∘ k) ⟨j.port ∘ e.port,
      fun i x => (j.value (e.port i) x).trans (e.value i (k x))⟩ u hu

theorem reindex (g : β → α) :
    AtArena f (Γ.reindex g) (w ∘ g) (fun i => d (g i)) (fun i => t (g i))
      (fun i => r (g i)) (fun i => a (g i)) := h.weaken ⟨id,fun _ _ => rfl⟩

theorem view (run : Loaded Γ w s)
    (e : ∀ i, IsSemisimpleRing (s i).P.coeff) (b : ∀ i, IsSemisimpleRing (s i).R.coeff) :
    Components.View Γ (fun i => ((a i).part (s i) (e i) (b i)).q) :=
  ⟨h.base.algebra,h.base.space,run.first,run.second,h.base.source,run.target,run.pLifts,run.rLifts⟩

theorem obstruction (u : ∀ i, Cut (ZMod (w i).j.p) (a i).Z)
    (hu : Rows Γ (fun i => (a i).B.residue) u) :
    Report f Γ w t r (P := P) (fun i => .stop (.inr ((a i).cut (u i)).result)) := by
  have shown := h.expose (g := id) ⟨id,fun _ _ => rfl⟩ u hu
  exact Report.stop _ (fun _ => rfl) fun _ eq =>
    h.record.visible.dispatch_cut _ h.record.packet (fun i => (a i).cut (u i)) shown f eq

end AtArena
end Reduction

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
