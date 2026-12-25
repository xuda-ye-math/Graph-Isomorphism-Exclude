module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Encoding

@[expose] public section

/-! # Matching the ordered fallback searches to the encoded branch -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
namespace Work
variable (z : Problem) (t : Request z)

variable (miss : detected z t = none)
include miss

theorem seven (e : (seed z t).T ≃* Alt 7)
    (found : small z t SmallAlt.seven = some e) : output z t = encode z t e := by
  dsimp only [output,Factors.recognize]
  split
  · rename_i h
    exact (Option.some_ne_none _ (h.symm.trans miss)).elim
  split
  · rename_i a h
    exact congrArg (encode z t) (Option.some.inj (h.symm.trans found))
  rename_i h
  exact (Option.some_ne_none _ (found.symm.trans h)).elim

variable (no : small z t SmallAlt.seven = none)
include no

theorem eight (e : (seed z t).T ≃* Alt 8)
    (found : small z t SmallAlt.eight = some e) : output z t = encode z t e := by
  dsimp only [output,Factors.recognize]
  split
  · rename_i h
    exact (Option.some_ne_none _ (h.symm.trans miss)).elim
  split
  · rename_i h
    exact (Option.some_ne_none _ (h.symm.trans no)).elim
  split
  · rename_i a h
    exact congrArg (encode z t) (Option.some.inj (h.symm.trans found))
  rename_i h
  exact (Option.some_ne_none _ (found.symm.trans h)).elim

theorem absent (last : small z t SmallAlt.eight = none) : output z t = [] := by
  have h := (excluded z t).mp ⟨miss,no,last⟩
  unfold output
  cases Factors.recognize (seed z t) with
  | letters hv e => exact (h ⟨_,hv,⟨e⟩⟩).elim
  | other => rfl

end Work

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
