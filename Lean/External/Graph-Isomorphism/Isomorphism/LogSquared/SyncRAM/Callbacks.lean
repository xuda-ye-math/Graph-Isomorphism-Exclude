module

public import Isomorphism.LogSquared.SyncRAM.Duel

@[expose] public section

/-! # Perform both returns on the paired cover -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Joint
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
open VectorEntry
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

open ShortBoards
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {main : GI.CFSG} {x : α → Host e} {u : ∀ i, Choice (x i) main}

namespace Running
variable (h : Running Γ u)
include h

variable (s : ∀ i, (u i).Schedule)

theorem ordinary (p : ∀ i, (u i).double.TestPair)
    (left : Word Γ (fun i => coset (u i).double.square (p i).left))
    (right : Word Γ (fun i => coset (u i).double.square (p i).right)) :
    Plays Γ (fun i => (s i).events (.ordinary (p i)))
      (fun i => GI.RAM.ShortRead.Pullback.reply (u i).double.square
        ((u i).value (.ordinary (p i)))) := by
  choose r solved hb using fun i => (s i).ordinary (p i)
  have hv := h.doubled.presentation (fun i => (x i).x.hd) (fun i => (u i).y.masked)
    (fun i => (u i).y.clip) p left right
  have hw := Panel.Frame.relay hv h.data.scale _ r solved
  exact hw.congr (fun _ => rfl) (fun i =>
    ((u i).double.restore_eq (r i)).trans
      (congrArg (GI.RAM.ShortRead.Pullback.reply (u i).double.square) (hb i).symm))

theorem centers (p : ∀ i, (u i).Pair)
    (hp : Word Γ (fun i => coset (u i).double.square (p i))) :
    Plays Γ (fun i => (s i).events (.centers (p i)))
      (fun i => GI.RAM.ShortRead.Pullback.reply (u i).double.square
        ((u i).value (.centers (p i)))) := by
  choose r solved hb using fun i => (s i).centers (p i)
  have hv := h.doubled.twin.presentation (fun i => (x i).x.hd) (fun i => (u i).y.masked) p hp
  have hw := Panel.Frame.relay hv h.data.scale _ r solved
  exact hw.congr (fun _ => rfl) (fun i =>
    ((u i).t.restore_eq (r i)).trans
      (congrArg (GI.RAM.ShortRead.Pullback.reply (u i).double.square) (hb i).symm))

end Running

end GI.LogSquared.Wide.Wire.Payload.Joint
end
