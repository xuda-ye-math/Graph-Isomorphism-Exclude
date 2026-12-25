module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Reps

@[expose] public section

/-! # Retrieving the orbit index from a key and a row -/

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
variable {b : α → Board}
namespace Access
variable (h : Access Γ b)
include h


theorem number (z : ∀ i, (b i).item) (hz : Word Γ (fun i => (b i).code (z i))) :
    Num Γ (fun i => ((b i).number (z i)).val) := by
  let n := fun i => (b i).count
  have k := h.lift n
  have p := (k.same (fun i => z i.1) (fun i => (b i.1).rep i.2)
    (hz.liftFin n) (k.rep Sigma.snd (Num.finIndex Γ n))).congr
    (fun i => congrArg (fun j => bit ((b i.1).number (z i.1) = j)) ((b i.1).read i.2))
  apply firstFin h.count (p := fun i j => (b i).number (z i) = j) p
    (fun i => (b i).number (z i)) (fun _ => rfl)
  intro i j hj e
  exact hj.ne (congrArg Fin.val e.symm)

end Access

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
