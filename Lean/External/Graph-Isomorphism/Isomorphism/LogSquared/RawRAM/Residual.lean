module

public import Isomorphism.LogSquared.RawRAM.Visible

@[expose] public section

/-! # Decoding the affine reply or the exact residual shape -/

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

abbrev Shape := c.q.job.Shape
abbrev WideOrbit := c.q.job.WideOrbit c.cap

def shape (z : c.Shape) :=
  GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route.shape (cover c.q.frame) z

def Stops (k : ℕ) : Prop :=
  ¬ c.fits k → ∀ z, c.screen.out = .inl z → c.s = [] ∧ c.a = z.answer

theorem residual (h : c.pending) :
    ∃ (z : c.Shape) (w : c.WideOrbit), c.screen.out = .inr (z,⟨w⟩) := by
  unfold pending at h
  cases e : c.screen.out with
  | inl => rw [e] at h; cases h
  | inr a => exact ⟨a.1,a.2.down,rfl⟩

theorem stopped {k : ℕ} (hs : c.Stops k) (hl : ¬ c.fits k) (h : ¬ c.pending) :
    c.s = [] ∧ c.summary = false :: c.output := by
  unfold pending at h
  unfold summary
  cases e : c.screen.out with
  | inl z =>
    obtain ⟨a,b⟩ := hs hl z e
    refine ⟨a,?_⟩
    unfold output
    rw [b]
    rfl
  | inr a => exact (h (by rw [e]; rfl)).elim

theorem body (z : c.Shape) (w : c.WideOrbit) (e : c.screen.out = .inr (z,⟨w⟩)) :
    c.summary = true :: c.shape z := by
  rw [summary,e]
  rfl

end Call

end GI.LogSquared.Feedback.RawPlay
end
