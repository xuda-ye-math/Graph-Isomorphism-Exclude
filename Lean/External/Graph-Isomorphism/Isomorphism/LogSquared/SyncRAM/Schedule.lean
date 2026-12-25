module

public import Isomorphism.LogSquared.SyncRAM.Paired
public import Isomorphism.LogSquared.SyncRAM.Central

@[expose] public section

/-! # Capture every request of the selected synchronized dialogue in its actual order -/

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

variable {h : Host e} {main : GI.CFSG}
namespace Choice
variable (u : Choice h main)

structure Schedule where
  events : u.TestAt → Script
  matching : ∀ z, events (.matching z) = u.front
  ordinary : ∀ z, u.Paired z (events (.ordinary z)) (u.value (.ordinary z))
  centers : ∀ p, u.Central p (events (.centers p)) (u.value (.centers p))
  trace : ∀ z, u.records z (events z)

theorem scheduled : Nonempty u.Schedule := by
  choose second hs ans using u.ordinary_call
  choose last hl exit using u.centers_call
  let events : u.TestAt → Script
    | .matching _ => u.front
    | .ordinary z => second z
    | .centers p => last p
  refine ⟨events,fun _ => rfl,ans,exit,?_⟩
  intro z
  cases z with
  | matching z => exact (u.match_call z).1
  | ordinary z => exact hs z
  | centers p => exact hl p

namespace Schedule
variable {u} (s : u.Schedule)

abbrev log (p : u.Program) := (u.tests p).flatMap s.events
abbrev script := s.log u.transcript

theorem captured :
    Local.Capture h.W h.P h.f u.y.node u.handlers.body (u.handlers.visits h.f) s.script :=
  Local.Capture.substitute (W := h.W) (P := h.P) (f := h.f) (x := u.y.node) u.transcript
    (fun i => (u.piece i).body) (v := fun i => (u.piece i).visits h.f)
    (s := s.events) (fun i _ => s.trace i)

end Schedule

theorem actual : u.handlers.body.run h.f = u.raw u.transcript := by
  unfold Stages.Plan.body
  erw [GI.Query.run_substitute]
  rfl

end Choice

end GI.LogSquared.Wide.Wire.Payload.Joint
end
