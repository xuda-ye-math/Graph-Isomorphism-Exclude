module

public import Isomorphism.SingleExponential.Auxiliary.Site.Choose

@[expose] public section

/-!
# Physical outcomes of the first two projections

An immediate terminal verdict needs no recursive children. A failed
projection supplies one smaller-domain question and its ordered reply
conversion. Success leaves a displayed strict common algebra.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open Adaptive TreeWire

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}

namespace Route.Visible

variable {z : ∀ i, (w i).Route} (h : Route.Visible Γ w z)
include h

theorem by_begin {out : α → Bits}
    (terminal : ∀ {β : Type} (e : β → α) (r : ∀ j, (w (e j)).x.Restriction),
      (∀ j, (z (e j)).beginAt = .terminal (r j)) →
      Word (Γ.reindex e) (fun j => (w (e j)).verdict (r j)) →
      Word (Γ.reindex e) (fun j => out (e j)))
    (probe : ∀ {β : Type} (e : β → α) (p : ∀ j, (w (e j)).Probe),
      (∀ j, (z (e j)).beginAt = .probe (p j)) →
      Probe.Ready (Γ.reindex e) (fun j => w (e j)) p →
      Word (Γ.reindex e) (fun j => out (e j)))
    (done : ∀ {β : Type} (e : β → α) (t : ∀ j, (w (e j)).Prepared),
      (∀ j, (z (e j)).beginAt = .done (t j)) →
      Prepared.Visible (Γ.reindex e) (fun j => w (e j)) t →
      Word (Γ.reindex e) (fun j => out (e j))) : Word Γ out := by
  apply h.board.by_project
  · intro β e he ht
    apply terminal e (fun j => (w (e j)).reject ((z (e j)).cut.empty (he j)))
    · intro j
      rw [Route.beginAt,show (z (e j)).project.1 = _ from ht j]
    exact Word.const _ (Codec.nat.put 0 ++ [false])
  · intro β e t ht hy hc
    apply probe e (fun j => (z (e j)).first (t j))
    · intro j
      rw [Route.beginAt,show (z (e j)).project.1 = _ from ht j]
    exact ((h.reindex e).leftQuestion t hy hc).ready
  · intro β e t ht hy hc
    apply probe e (fun j => (z (e j)).second (t j))
    · intro j
      rw [Route.beginAt,show (z (e j)).project.1 = _ from ht j]
    exact ((h.reindex e).rightQuestion t hy hc).ready
  · intro β e t ht s
    apply done e (fun j => ⟨z (e j),t j⟩)
    · intro j
      rw [Route.beginAt,show (z (e j)).project.1 = _ from ht j]
    exact ⟨h.reindex e,s⟩

end Route.Visible

namespace Visible

variable (h : Visible Γ w)
include h

theorem by_start (d : ∀ i, Forest.Displayed (w i).x)
    (masks : Word Γ (fun i => DomainWire.encode (d i))) {out : α → Bits}
    (terminal : ∀ {β : Type} (e : β → α) (r : ∀ j, (w (e j)).x.Restriction),
      (∀ j, (w (e j)).start (d (e j)) = .terminal (r j)) →
      Word (Γ.reindex e) (fun j => (w (e j)).verdict (r j)) →
      Word (Γ.reindex e) (fun j => out (e j)))
    (probe : ∀ {β : Type} (e : β → α) (p : ∀ j, (w (e j)).Probe),
      (∀ j, (w (e j)).start (d (e j)) = .probe (p j)) →
      Probe.Ready (Γ.reindex e) (fun j => w (e j)) p →
      Word (Γ.reindex e) (fun j => out (e j)))
    (done : ∀ {β : Type} (e : β → α) (t : ∀ j, (w (e j)).Prepared),
      (∀ j, (w (e j)).start (d (e j)) = .done (t j)) →
      Prepared.Visible (Γ.reindex e) (fun j => w (e j)) t →
      Word (Γ.reindex e) (fun j => out (e j))) : Word Γ out := by
  apply h.by_route d masks
  · intro β e r hr hw
    exact terminal e r (fun j => by rw [start,hr]) hw
  intro β e z hz a
  have eq (j) : (w (e j)).start (d (e j)) = (z j).beginAt := by rw [start,hz]
  exact a.by_begin
    (fun f r hr => terminal (e ∘ f) r (fun j => (eq (f j)).trans (hr j)))
    (fun f p hp => probe (e ∘ f) p (fun j => (eq (f j)).trans (hp j)))
    (fun f t ht => done (e ∘ f) t (fun j => (eq (f j)).trans (ht j)))

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site
