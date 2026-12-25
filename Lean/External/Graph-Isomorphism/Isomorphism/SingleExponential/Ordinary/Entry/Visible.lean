module

public import Isomorphism.First.Quartic.Ordinary.Residual.Visible

@[expose] public section

/-!
# Bounding a mixed execution by its visible input

Every reached ordinary and auxiliary node is paid at the same numerical
bound. This argument uses the actual wire and the actual transcript.
No numerical charge from the simulated local dialogue is required.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Kernels

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe u

variable {d e : ℕ} {j : Internal d} {R : Frame j} {c : Rules} {X : Tariff.Auxiliary.{u}}
    (K : Kernels) (A : AuxWire X)
    (P : (Mixed.family R e X).Program (fun z : R.Request c => z.val.Reply))
    (f : ∀ z : R.Request c, z.val.Reply) (he : R.Exact) (hm : 0 < R.taskMass)

def VisibleAt (m fee : ℕ) : Prop :=
  ∀ N, fee ≤ N →
    (∀ y : Mixed.Ticket R e, Reach P f (root R e X he hm) (.inl y) →
      (A.visible R e c).Local P f (.inl y) m d K.ordinary (regularVisible R y) (K.A * N ^ K.b)) ∧
    (∀ z : X.Job, Reach P f (root R e X he hm) (.inr z) →
      (A.visible R e c).Local P f (.inr z) m d K.extra (A.input z) (K.C * N ^ K.t))

theorem visible_at {m fee : ℕ} (h : K.VisibleAt A P f he hm m fee)
    (hf : 1 ≤ fee) :
    (A.visible R e c).Executes P f (root R e X he hm) m d K.code
      (K.factor * fee ^ K.power) := by
  obtain ⟨ord,aux⟩ := h fee le_rfl
  obtain ⟨ho,ha⟩ := K.prices fee hf
  apply Wire.execute
  intro x hx
  cases x with
  | inl y =>
    exact Wire.Local.selected (b := false) (regular := K.ordinary)
      (auxiliary := K.extra) (ord y hx) ho
  | inr z =>
    exact Wire.Local.selected (b := true) (regular := K.ordinary)
      (auxiliary := K.extra) (aux z hx) ha

end GI.Quartic.OrdinaryRAM.Kernels
