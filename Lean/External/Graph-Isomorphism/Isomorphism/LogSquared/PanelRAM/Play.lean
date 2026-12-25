module

public import Isomorphism.LogSquared.PanelRAM.Transcript

@[expose] public section

/-! # Read selected and ordinary chart transcripts at the logarithmic-square clock -/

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

theorem reads (main : GI.CFSG) : Reads (rule (e := e) main) := by
  intro α Γ x h w l y ok inp
  let _ := GI.LogSquared.CoreRAM.Clock.short main
  choose z aligned rest using ok
  choose s iw il iy using rest
  have data : Jobs.ChartRAM.Data Γ (fun i => (z i).y.setting.X) :=
    Jobs.ChartRAM.Data.of_word (inp.congr iw)
  have run : Running Γ z := ⟨h,⟨data,h.degree,h.scale⟩,aligned⟩
  exact (run.run s).congr (fun i => (il i).symm) (fun i => (iy i).symm)

end GI.LogSquared.Wide.Wire.Payload.Panel
end
