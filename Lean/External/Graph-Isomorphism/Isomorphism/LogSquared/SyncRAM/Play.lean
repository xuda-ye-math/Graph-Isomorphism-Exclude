module

public import Isomorphism.LogSquared.SyncRAM.Execute
public import Isomorphism.LogSquared.SyncRAM.Write

@[expose] public section

/-! # Replay each attachment from its original packet and shared host -/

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

theorem reads (main : GI.CFSG) : Reads (rule (e := e) main) := by
  intro α Γ x display w l r ok hw
  choose v b s a admitted iw il ir using ok
  have data : Jobs.Join.Data Γ (fun i => (v i).q) := Jobs.Join.Data.of_word (hw.congr iw)
  have h : Known Γ v := ⟨display,data⟩
  exact (h.execute b s a admitted).congr (fun i => (il i).symm) (fun i => (ir i).symm)

end GI.LogSquared.Wide.Wire.Payload.Joint
end
