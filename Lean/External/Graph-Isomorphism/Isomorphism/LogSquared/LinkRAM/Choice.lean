module

public import Isomorphism.LogSquared.LinkRAM.Policy

@[expose] public section

/-! # Reading the exact public outcome of each selected leaf -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Job.Link

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Tasks GI.Bound
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM (AuxWire)
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM
open GI.Faithful.Ordinary.Frame
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open Bilateral Equations

variable {α : Type} {k : ℕ} {d : α → ℕ} {A : Solver k} {R : α → Residual k}
    {extra : α → Bits}


def family (d : α → ℕ) (A : Solver k) (R : α → Residual k) (i : α) : Pass.Policy :=
  justAffine (d i) (policy (d i) A (R i))

abbrev Leaf (d : α → ℕ) (A : Solver k) (R : α → Residual k) :=
  RawPlay.Call (family d A R)

variable (c : Leaf d A R)

theorem live : policy (d c.i) A (R c.i) c.v.x c.job c.a c.s := c.live

theorem degree : c.v.x.d = d c.i := (live c).1

theorem small_result (hs : c.fits k) :
    c.a = (Equations.small c.job (A c.v.x.d) hs).1.answer ∧ c.s = [] := by
  have h := (live c).2
  change Equations.Fits c.job k at hs
  rw [dite_eq_left hs] at h
  exact h

theorem stops : c.Stops k := by
  intro hl a ha
  have h := (live c).2
  change ¬ Equations.Fits c.job k at hl
  change (screen c.job).out = .inl a at ha
  rw [dite_eq_right hl,ha] at h
  exact ⟨h.2,h.1⟩

theorem remaining (p : RawPlay.Pending (family d A R) k) :
    R p.i p.v.x p.job p.request p.a p.s := by
  have h := (live p.toCall).2
  have hl : ¬ Equations.Fits p.job k := p.large
  have ha : (screen p.job).out = .inr (p.z,⟨p.wide⟩) := p.shown
  rw [dite_eq_right hl,ha] at h
  exact h

end GI.LogSquared.Wide.Wire.Job.Link
end
