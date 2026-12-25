module

public import Isomorphism.LogSquared.LiveRAM.Contracts

@[expose] public section

/-! # Recovering the actual branch from the tested shape -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {ι : Type} {d : ι → ℕ} {C : ι → Contracts} {rest : ι → Bits}

def scheme (d : ι → ℕ) (C : ι → Contracts) (i : ι) :=
  justAffine (d i) (CompactPlay.policy (d i) (C i).result)

abbrev Site (d : ι → ℕ) (C : ι → Contracts) := RawPlay.Pending (scheme d C) 0

variable (p : Site d C)

theorem live : CompactPlay.policy (d p.i) (C p.i).result p.v.x p.job p.a p.s :=
  p.live

theorem facts : (C p.i).result p.v.x p.job p.request p.a p.s := by
  have h := (live p).2
  have a : (Equations.screen p.job).out = .inr (p.z,⟨p.wide⟩) := p.shown
  rw [a] at h
  exact h

theorem inside : Inside p.v.x p.job := (facts p).1

theorem projected (ho : p.only) :
    ∃ a, p.a = (p.through ho).pull a ∧ (C p.i).top p.v.x p.job p.request ho a p.s := by
  have h := (facts p).2
  rw [dite_eq_left (show p.job.task.topOnly p.v.x.F from ho)] at h
  exact h

theorem active (ha : ¬ p.only) : (C p.i).active p.v.x p.job p.request p.a p.s := by
  have h := (facts p).2
  rw [dite_eq_right (show ¬ p.job.task.topOnly p.v.x.F from ha)] at h
  exact h

theorem linear (ha : ¬ p.only) (v : p.q.frame.V) (hv : p.q.job.origin = some v)
    (eq : p.z = .linear v hv) : (C p.i).linear p.v.x p.job v hv p.a p.s := by
  have h := active p ha
  rw [Contracts.active,p.exact_shape,eq] at h
  exact h

theorem perfect (ha : ¬ p.only) (z : p.q.job.Seed)
    (hn : ¬ Principal p.q.frame.action p.q.job.f) (eq : p.z = .perfect z hn) :
    (C p.i).perfect p.v.x p.job z hn p.a p.s := by
  have h := active p ha
  rw [Contracts.active,p.exact_shape,eq] at h
  exact h

end GI.LogSquared.Wide.Wire.LivePlay
end
