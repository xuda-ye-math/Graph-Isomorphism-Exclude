module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Children

@[expose] public section

/-!
# The optional final request and its clipped reply
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers

namespace Delivery

variable {s : Source} (a : Delivery s)

abbrev output (q : Query s.MarkReply s.Answer) :=
  Jobs.vectorReply s.N (s.shortened (a.result q))

end Delivery

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h


variable (a : ∀ i, Delivery (u i))
    (hs : ∀ i, (u i).Short (w i))
    (t : ∀ i, (u i).TopAnswer)
    (ht : Word Γ (fun i => Jobs.response (u i).readout (t i)))
    (hc : ∀ i, GI.Tables.Compact (u i).x.F.degree (t i))
    (b : ∀ i, (u i).Probe)
    (hb : Word Γ (fun i => Jobs.response (u i).overKernel (b i)))

include hs ht hc hb

theorem playPresent (v : ∀ i, (u i).ChartCoset)
    (hv : ∀ i, (u i).allowed (w i) (t i) = some (v i)) :
    Plays Γ (fun i => (a i).trace ((u i).pending (w i) (t i) (b i)))
      (fun i => (a i).output ((u i).pending (w i) (t i) (b i))) := by
  let y := fun i => (u i).normalized (v i)
  have fit := fun i => (u i).fits_request (w i) (t i) (hs i) (hc i) (v i) (hv i)
  have play := h.fields.playChart a b y fit (h.request t ht v hv b hb)
  let c := fun i => (a i).chart (b i) (y i)
  have finish : Plays Γ (fun i => (a i).path ((u i).requestMark (b i) (y i)))
      (fun i => Jobs.vectorReply (u i).N ((u i).conclusion (b i) (v i) (c i))) := by
    apply play.finish
    intro β e hw
    exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).conclusion
      (fun j => t (e j)) (ht.reindex e) (fun j => v (e j)) (fun j => hv (e j))
      (fun j => b (e j)) (hb.reindex e) (fun j => c (e j)) hw
  apply finish.congr
  · intro i
    rw [(u i).pending_some (w i) (t i) (b i) (v i) (hv i)]
    exact (List.append_nil _).symm
  · intro i
    rw [(u i).pending_some (w i) (t i) (b i) (v i) (hv i)]
    rfl

theorem playPending :
    Plays Γ (fun i => (a i).trace ((u i).pending (w i) (t i) (b i)))
      (fun i => (a i).output ((u i).pending (w i) (t i) (b i))) := by
  let z := fun i => (u i).allowed (w i) (t i)
  have test := emptyBit (z := z) (fun i => Jobs.response (u i).Cover.subtype)
    (h.allowed t ht) (fun _ => rfl) (fun _ _ => rfl)
  apply Plays.option test
  · intro β e hv
    apply (Plays.done (Word.bit (Γ.reindex e) false)).congr
    · intro i
      rw [(u (e i)).pending_none _ _ _ (hv i)]
      rfl
    · intro i
      rw [(u (e i)).pending_none _ _ _ (hv i)]
      rfl
  · intro β e v hv
    exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).playPresent
      (fun j => a (e j)) (fun j => hs (e j)) (fun j => t (e j))
      (ht.reindex e) (fun j => hc (e j)) (fun j => b (e j)) (hb.reindex e) v hv

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
