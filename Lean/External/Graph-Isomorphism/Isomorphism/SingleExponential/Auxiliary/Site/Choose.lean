module

public import Isomorphism.SingleExponential.Auxiliary.Site.Setup

@[expose] public section

/-!
# Choosing the initial route

The selector first reads the normalization tag and then tests activity
on the ordered narrow partition. A surviving path carries the displayed
union mask and its complement.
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

namespace Visible

variable (h : Visible Γ w)
include h

theorem by_route (d : ∀ i, Forest.Displayed (w i).x)
    (masks : Word Γ (fun i => DomainWire.encode (d i))) {out : α → Bits}
    (terminal : ∀ {β : Type} (e : β → α) (r : ∀ j, (w (e j)).x.Restriction),
      (∀ j, (w (e j)).route (d (e j)) = .inl (r j)) →
      Word (Γ.reindex e) (fun j => (w (e j)).verdict (r j)) →
      Word (Γ.reindex e) (fun j => out (e j)))
    (chosen : ∀ {β : Type} (e : β → α) (z : ∀ j, (w (e j)).Route),
      (∀ j, (w (e j)).route (d (e j)) = .inr (z j)) →
      Route.Visible (Γ.reindex e) (fun j => w (e j)) z →
      Word (Γ.reindex e) (fun j => out (e j))) : Word Γ out := by
  let P := fun i => DomainWire.hasParts (d i)
  apply cases_word (DomainWire.tag d masks)
  · let e := @Subtype.val α P
    choose b hb using fun j : Subtype P => Partition.of_parts (w := w (e j)) (d (e j)) j.property
    have v : Word (Γ.reindex e) (fun j => DomainWire.packet (b j).d (b j).three) :=
      (masks.reindex e).congr fun j => by rw [Function.comp_apply,hb]; rfl
    have a := (DomainWire.read (d := fun j => (b j).d) (e := fun j => (b j).three) v).1
    let Q := fun j => (b j).active = none
    apply cases_word (P := Q) ((h.reindex e).inactive a)
    · let f := @Subtype.val (Subtype P) Q
      let c := fun j : Subtype Q => Model.inactive (w (e (f j))).localPair
        (b (f j)).d.parts j.property
      apply terminal (e ∘ f) _ _ ((h.reindex (e ∘ f)).constant c)
      intro j
      exact (congrArg (w (e (f j))).route (hb (f j))).trans ((b (f j)).inactive_eq j.property)
    let f := @Subtype.val (Subtype P) (fun j => ¬ Q j)
    have found : ∀ j, ∃ t, (b (f j)).active = some t := by
      intro j
      cases eq : (b (f j)).active with
      | none => exact (j.property eq).elim
      | some t => exact ⟨t,rfl⟩
    choose t ht using found
    have s := (h.reindex (e ∘ f)).path (fun j => b (f j)) (Word.reindex a f) t ht
    apply chosen (e ∘ f) _ _ s
    intro j
    exact (congrArg (w (e (f j))).route (hb (f j))).trans ((b (f j)).path_eq _ (ht j))
  let e := @Subtype.val α (fun i => ¬ P i)
  choose t ht using fun j : {i // ¬ P i} => Partition.no_parts (w := w (e j)) (d (e j)) j.property
  apply terminal e _ _ ((h.reindex e).trivial t)
  intro j
  rw [ht]
  rfl

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site
