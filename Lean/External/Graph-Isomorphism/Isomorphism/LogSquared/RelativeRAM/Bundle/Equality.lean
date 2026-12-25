module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Membership

@[expose] public section

/-! # Testing equality of names and incidences -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeBundlePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.Flags
variable {k j : α → ℕ}

theorem same_name (a c : ∀ i, Name (k i) (j i))
    (u : Word Γ (fun i => nameCode (a i))) (w : Word Γ (fun i => nameCode (c i))) :
    Num Γ (fun i => bit (a i = c i)) := by
  apply (Cover.Shown.equal (A := Selector.numbers ∘ k) (I := fun i => (a i).val)
    (J := fun i => (c i).val) u w).congr
  intro i
  exact congrArg bit (propext Subtype.ext_iff.symm)

theorem same_mark (a c : ∀ i, Mark (k i) (j i))
    (u : Word Γ (fun i => markCode (a i))) (w : Word Γ (fun i => markCode (c i))) :
    Num Γ (fun i => bit (a i = c i)) := by
  have e := same_name (fun i => upper (a i)) (fun i => upper (c i))
    (pair_name (a := fun i => (a i).val) u) (pair_name (a := fun i => (c i).val) w)
  have f := First.Direct.Mask.equal (x := fun i => slot (a i)) (y := fun i => slot (c i))
    (pair_slot (a := fun i => (a i).val) u) (pair_slot (a := fun i => (c i).val) w)
  apply (bit_and e f).congr
  intro i
  exact congrArg bit (propext ⟨fun h => Subtype.ext (Prod.ext h.1 h.2),
    fun h => ⟨congrArg Star.Flags.upper h,congrArg Star.Flags.slot h⟩⟩)

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
