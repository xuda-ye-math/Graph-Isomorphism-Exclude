module

public import Isomorphism.LogSquared.SyncRAM.Blank

@[expose] public section

/-! # The deterministic decoding suffix issues no additional queries -/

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

theorem same_requests {I A B : Type} {Y : I → Type} (f : ∀ i, Y i)
    (m : GI.Query Y A) (g : A → B) (k : ℕ) :
    (m.bind (fun a => GI.Query.charge k (.done (g a)))).requests f = m.requests f := by
  simp only [GI.Query.requests_bind,GI.Query.requests,List.append_nil]

theorem same_run {I A B : Type} {Y : I → Type} (f : ∀ i, Y i)
    (m : GI.Query Y A) (g : A → B) (k : ℕ) :
    (m.bind (fun a => GI.Query.charge k (.done (g a)))).run f = g (m.run f) := by
  simp only [GI.Query.run_bind,GI.Query.run]

end GI.LogSquared.Wide.Wire.Payload.Joint
end
