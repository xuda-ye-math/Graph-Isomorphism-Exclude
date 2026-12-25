module

public import Isomorphism.LogSquared.PanelRAM.Matching
public import Isomorphism.LogSquared.PanelRAM.Relay

@[expose] public section

/-! # Play the ordinary and doubled frames at their recorded chart positions -/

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


variable {main : GI.CFSG} {x : α → Host e} {z : ∀ i, Visit (x i) main}

namespace Running
variable (h : Running Γ z)
include h
variable (s : ∀ i, (z i).Schedule)

theorem ordinary (u : ∀ i, Test (z i).y.H)
    (left : Word Γ (fun i => coset (z i).y.H.subtype (u i).left))
    (right : Word Γ (fun i => coset (z i).y.H.subtype (u i).right)) :
    Plays Γ (fun i => (s i).events (.ordinary (u i)))
      (fun i => GI.RAM.ShortRead.Pullback.reply (z i).y.H.subtype
        ((z i).value (.ordinary (u i)))) := by
  choose r solved hb using fun i => (s i).ordinary (u i)
  have hv := h.given.presentation (fun i => (x i).x.hd) (fun i => (z i).y.mask) u left right
  have hw := Frame.relay hv h.data.scale _ r solved
  apply Plays.finish hw
  intro β f recv
  apply ((h.given.reindex f).packed (fun i => r (f i)) recv).congr
  intro i
  exact congrArg (GI.RAM.ShortRead.Pullback.reply (z (f i)).y.H.subtype) (hb (f i)).symm

theorem centers (hs : ∀ i, (z i).y.C.selected = true) (p : ∀ i, (z i).y.Pair)
    (hp : Word Γ (fun i => coset (Wreath.square (z i).y.H.subtype) (p i))) :
    Plays Γ (fun i => (s i).events (.centers (p i)))
      (fun i => GI.RAM.ShortRead.Pullback.reply (Wreath.square (z i).y.H.subtype)
        ((z i).value (.centers (p i)))) := by
  let t := fun i => (z i).y.twin (hs i)
  have ht : Twin.Input Γ t := ⟨h.given⟩
  choose r solved hb using fun i => (s i).centers (hs i) (p i)
  have hv := ht.presentation (fun i => (x i).x.hd) (fun i => (z i).y.mask) p hp
  have hw := Frame.relay hv h.data.scale _ r solved
  exact hw.congr (fun _ => rfl) (fun i =>
    ((t i).restore_eq (r i)).trans (congrArg (GI.RAM.ShortRead.Pullback.reply (t i).square)
      (hb i).symm))

end Running

end GI.LogSquared.Wide.Wire.Payload.Panel
end
