module

public import Isomorphism.LogSquared.SyncRAM.Certificate

@[expose] public section

/-! # Project a chart certificate to the uniquely tested branch -/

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

variable {h : Host e}
namespace Scene
variable (y : Scene h)
variable (main : GI.CFSG) (b : Budget h)

variable {l : Script} {z : y.result} (ok : y.Certificate main b l z)
include ok

theorem empty_case (hb : y.x.blank) : Basic.EmptyAnswer y.x hb l z := by
  unfold Certificate at ok
  erw [dite_eq_left hb] at ok
  exact ok

theorem direct_case (hn : ¬ y.x.blank) (hs : y.C.selected ≠ true) :
    Basic.DirectAnswer y.x hn l z := by
  unfold Certificate at ok
  erw [dite_eq_right hn,dite_eq_right hs] at ok
  exact ok

theorem large_case (hn : ¬ y.x.blank) (hs : y.C.selected = true) :
    ∃ s : (y.select main b hn hs).Schedule, l = s.script ∧ z = (y.select main b hn hs).packed := by
  unfold Certificate at ok
  erw [dite_eq_right hn,dite_eq_left hs] at ok
  exact ok

end Scene

end GI.LogSquared.Wide.Wire.Payload.Joint
end
