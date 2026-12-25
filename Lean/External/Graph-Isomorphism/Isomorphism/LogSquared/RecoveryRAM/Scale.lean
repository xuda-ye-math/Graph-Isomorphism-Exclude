module

public import Isomorphism.LogSquared.RecoveryRAM.Bind

@[expose] public section

/-! # Reading the polynomial row bound from the unchanged root packet -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

theorem rows {d : α → ℕ} {j : ∀ i, Internal (d i)} (e : ℕ)
    (hd : Num Γ d) (hw : Word Γ (fun i => (j i).payload.encode)) :
    Num Γ (fun i => Equations.rowsBound (j i) e) := by
  have hm : Num Γ (fun i => (j i).measure) := (Num.const Γ 16).add hw.length
  exact First.Cap.fixed_power
    (First.Cap.fixed_power ((hd.add (Num.const Γ 2)).mul hm) (Track.Child.sizePower e))
    Equations.rowPower

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
