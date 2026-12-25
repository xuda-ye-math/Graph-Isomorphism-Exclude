module

public import Isomorphism.SingleExponential.Auxiliary.History.Route
public import Isomorphism.SingleExponential.Auxiliary.Double.Dispatch

@[expose] public section

/-!
# Dispatch from a physically routed restart

The same branch handles both updating a live packet and executing
a final decision against the ordered log of returned restrictions.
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

open First.Quartic.Inflation Affine.Mixed

abbrev current {w : Site} (t : w.Prepared) (r : t.Ready) : t.equation.Current :=
  ⟨r.1,r.2.val⟩

namespace Routed

variable {α : Type} {Γ : Formula.Context α} {c : ℕ} {w : α → Site}
    {t : ∀ i, (w i).Prepared} {v : ∀ i, (t i).Visit ((w i).Task c)}
    {r : ∀ i, (t i).Ready} {z : ∀ i, (t i).Restart (r i)}
    (h : Routed Γ w t (fun i => (t i).current (r i)) z)
    (f : Components.entries.Steps c)
    (packet : Word Γ (fun i => (t i).packet (r i)))
    (eq : ∀ i, v i (r i) = .inr (z i))

include h packet eq

theorem branches {out : α → Bits}
    (go : ∀ {β : Type} (e : β → α),
      Dispatch f (Γ.reindex e) (fun j => w (e j)) (fun j => t (e j))
        (fun j => v (e j)) (fun j => r (e j)) →
      Word (Γ.reindex e) (fun j => out (e j))) : Word Γ out := by
  apply h.run
  · intro β e he hz
    apply go e
    exact Dispatch.empty (packet.reindex e) he
      (fun j => (eq (e j)).trans (congrArg Sum.inr (hz j)))
  · intro β e b hb q
    apply go e
    exact Dispatch.proper (packet.reindex e) b
      (fun j => (eq (e j)).trans (congrArg Sum.inr (hb j))) q
  intro β e y lt hy hyw
  apply go e
  exact Dispatch.restart y lt (fun j => (eq (e j)).trans (congrArg Sum.inr (hy j))) hyw

theorem dispatch : Dispatch f Γ w t v r := by
  constructor
  · exact h.branches f packet eq (fun _ d => d.advance)
  intro a ha seen todo cut log
  apply h.branches f packet eq
  intro β e d
  exact d.final (fun j => a (e j)) (fun j => ha (e j))
    (seen ∘ e) (todo ∘ e) (fun j => cut (e j)) (log.reindex e)

end Routed

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
