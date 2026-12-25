module

public import Isomorphism.LogSquared.RawRAM.Test

@[expose] public section

/-! # A visible affine reply or a tagged residual equation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide
variable {ι : Type} {B : ι → Pass.Policy}

namespace Call
variable (c : Call B)
def summary := GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route.summary (cover c.q.frame) c.screen.out
def pending := c.screen.out.isRight = true
end Call

variable (c : α → Call B)

theorem screen_word (hw : Word Γ (fun i => (c i).input))
    (hc : Num Γ (fun i => (c i).cap)) :
    Word Γ (fun i => (c i).summary) := by
  have hv := GI.RAM.First.Quartic.Inflation.Affine.Data.read
    (M := fun i => (c i).q.frame) (u := fun i => cover (c i).q.frame)
    (x := fun i => (c i).q.job) hw
  exact GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route.screen hv (fun i => GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route.view (c i).v (c i).q (c i).points)
    (fun i => (c i).q.simple) GI.RAM.First.Quartic.Inflation.Affine.Probe.computes hc

theorem pending_test (hw : Word Γ (fun i => (c i).summary)) :
    Num Γ (fun i => bit (c i).pending) := by
  apply (hw.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
  intro i
  unfold Call.summary Call.pending
  cases (c i).screen.out with
  | inl => exact (bit_false (by decide : false ≠ true)).symm
  | inr => exact (bit_true rfl).symm

end GI.LogSquared.Feedback.RawPlay
end
