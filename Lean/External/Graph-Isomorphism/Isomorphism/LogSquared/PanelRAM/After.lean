module

public import Isomorphism.LogSquared.PanelRAM.Callbacks

@[expose] public section

/-! # Charge each dependent callback only after the preceding answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Panel
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000

open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Service GI.Height
open GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.ShortRead.Pullback
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

open ShortBoards
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]


variable {main : GI.CFSG} {x : α → Host e} {w : ∀ i, Visit (x i) main}

namespace Running
variable (h : Running Γ w)
include h
variable (s : ∀ i, (w i).Schedule)

variable (hs : ∀ i, (w i).y.setting.C.selected = true)
include hs

theorem close (z : ∀ i, Option (w i).y.Pair)
    (hz : Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (Wreath.square (w i).y.setting.H.subtype) (z i))) :
    Plays Γ (fun i => (s i).log (GI.Abelian.Preliminary.close (z i)))
      (fun i => (w i).output (GI.Abelian.Preliminary.close (z i))) := by
  apply Replies.switch (fun i => Wreath.square (w i).y.setting.H.subtype) z hz
    (fun i p => (s i).log (GI.Abelian.Preliminary.close p))
    (fun i p => (w i).output (GI.Abelian.Preliminary.close p))
    (fun _ => ⟨rfl,rfl⟩)
  intro β e p hp
  have hh := h.reindex e
  have hc := hh.centers (fun i => s (e i)) (fun i => hs (e i)) p hp
  refine Plays.congr (Plays.finish hc ?_) (fun _ => (List.append_nil _).symm)
    (fun _ => rfl)
  intro γ f recv
  exact Replies.exit (fun i => (w (e (f i))).y.setting.H.subtype)
    ((hh.reindex f).given.data.degree) (fun i => (w (e (f i))).value (.centers (p (f i)))) recv

theorem next (b : ∀ i, GeneratorCoset (w i).y.setting.H)
    (hb : Word Γ (fun i => coset (w i).y.setting.H.subtype (b i))) :
    Plays Γ (fun i => (s i).log ((w i).y.setting.linked.next (w i).y.setting.left (some (b i))))
      (fun i => (w i).output ((w i).y.setting.linked.next (w i).y.setting.left (some (b i)))) := by
  let z := fun i => (w i).y.setting.compare (b i)
  have hw := h.ordinary s z (h.given.compare_left hs b) (h.given.compare_right hs b hb)
  let a := fun i => (w i).value (.ordinary (z i))
  let p := fun i => (w i).y.setting.finish (b i) (a i)
  apply Plays.bind hw (r := fun i => (s i).log (GI.Abelian.Preliminary.close (p i)))
  intro β e recv
  have hh := h.reindex e
  have hp := hh.given.finish (fun i => hs (e i)) (fun i => b (e i))
    (hb.reindex e) (fun i => a (e i)) recv
  exact hh.close (fun i => s (e i)) (fun i => hs (e i)) (fun i => p (e i)) hp

theorem afterMatching (r : ∀ i, (w i).answers)
    (hr : Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (w i).y.setting.H.subtype (r i))) :
    Plays Γ (fun i => (s i).log ((w i).y.setting.linked.next (w i).y.setting.left ((w i).y.setting.candidate (r i))))
      (fun i => (w i).output ((w i).y.setting.linked.next (w i).y.setting.left ((w i).y.setting.candidate (r i)))) := by
  apply Replies.switch (fun i => (w i).y.setting.H.subtype) _ (h.given.candidate r hr hs)
    (fun i p => (s i).log ((w i).y.setting.linked.next (w i).y.setting.left p))
    (fun i p => (w i).output ((w i).y.setting.linked.next (w i).y.setting.left p)) (fun _ => ⟨rfl,rfl⟩)
  intro β e b hb
  exact (h.reindex e).next (fun i => s (e i)) (fun i => hs (e i)) b hb

end Running

end GI.LogSquared.Wide.Wire.Payload.Panel
end
