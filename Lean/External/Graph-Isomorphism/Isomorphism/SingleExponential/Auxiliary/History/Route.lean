module

public import Isomorphism.SingleExponential.Auxiliary.History.Subspace

@[expose] public section

/-!
# Routing the outcome of a forced subspace cut

The final instruction is either immediate rejection, a proper
question with its physical reply conversion, or the packet for
a balanced history of strictly lower rank.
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

structure Routed {α : Type} (Γ : Formula.Context α) (w : α → Site) (t : ∀ i, (w i).Prepared)
    (x : ∀ i, (t i).equation.Current)
    (z : ∀ i, Record.Restart (t i).first (t i).second (t i).route.answer (x i).1) : Prop where
  run : ∀ {out : α → Bits},
    (∀ {β : Type} (e : β → α) (he : ∀ j, (t (e j)).route.answer = ∅),
      (∀ j, z (e j) = .empty (he j)) →
      Word (Γ.reindex e) (fun j => out (e j))) →
    (∀ {β : Type} (e : β → α) (b : ∀ j, (t (e j)).Bad),
      (∀ j, z (e j) = .proper (b j)) →
      Probe.Ready (Γ.reindex e) (fun j => w (e j)) (fun j => (t (e j)).ask (b j)) →
      Word (Γ.reindex e) (fun j => out (e j))) →
    (∀ {β : Type} (e : β → α) (y : ∀ j, (t (e j)).Ready)
      (lt : ∀ j, (y j).1 < (x (e j)).1),
      (∀ j, z (e j) = .smaller (y j) (lt j)) →
      Word (Γ.reindex e) (fun j => (t (e j)).packet (y j)) →
      Word (Γ.reindex e) (fun j => out (e j))) →
    Word Γ out

namespace Forced

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} {x : ∀ i, (t i).equation.Current}
    {s : ∀ i, (t i).equation.Forced (x i)} (h : Forced Γ w t x s)
include h

theorem routed : Routed Γ w t x (fun i => (s i).restart) := by
  constructor
  intro out empty proper smaller
  apply by_unit (b := fun i => ((t i).equation.basis (x i)).2)
    (q := fun i => (s i).choose) h.choose
  · intro β e hu
    choose he hz using fun j => (s (e j)).absent (hu j)
    exact empty e he hz
  intro β e u hu hw
  have a := (h.reindex e).impose u hu hw
  apply a.by_solve
  · intro γ f b hb
    exact proper (e ∘ f) b (fun j => (s (e (f j))).failed _ (hu (f j)) _ (hb j))
  intro γ f v hv av
  let y := fun j => (s (e (f j))).update (u (f j)) (hu (f j)) (v j)
  have hy := updated (s := fun j => s (e (f j))) (fun j => u (f j)) (fun j => hu (f j))
    (a.reindex f) v av
  apply ((a.reindex f).input.by_restore y hy)
  · intro δ g b hb
    exact proper (e ∘ f ∘ g) b
      (fun j => (s (e (f (g j)))).missed _ (hu (f (g j))) _ (hv (g j)) _ (hb j))
  intro δ g r hr pack
  exact smaller (e ∘ f ∘ g) (fun j => (r j).val)
    (fun j => lt_of_le_of_lt (r j).property (s (e (f (g j)))).strict)
    (fun j => (s (e (f (g j)))).restored _ (hu (f (g j))) _ (hv (g j)) _ (hr j)) pack

end Forced

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
