module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Access

@[expose] public section

/-! # Reading the orbit equivalence relation on a board -/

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
variable {b : α → Board} {z : ∀ i, (b i).item}

theorem row_of (h : Word Γ (fun i => (b i).code (z i))) :
    Num Γ (fun i => (z i).2.val) :=
  h.headField.congr (fun _ => field_zero _ _)

theorem key_of (h : Word Γ (fun i => (b i).code (z i))) :
    Word Γ (fun i => (b i).key (z i).1) :=
  (h.afterFields (Num.const _ 1)).congr (fun _ => First.Restrict.after_one _ _)

namespace Access

theorem same (h : Access Γ b) (x y : ∀ i, (b i).item)
    (hx : Word Γ (fun i => (b i).code (x i))) (hy : Word Γ (fun i => (b i).code (y i))) :
    Num Γ (fun i => bit ((b i).number (x i) = (b i).number (y i))) := by
  have r : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  have t := h.equal r (fun i => (x i).1) (fun i => (y i).1) (key_of hx) (key_of hy)
  have w := h.gens r (fun i => (x i).1) (key_of hx)
  apply (bit_and t (reachable h.action (fun i => (b i).P.gens (x i).1) w
    (fun i => (x i).2) (fun i => (y i).2) (row_of hx) (row_of hy))).congr
  intro i
  simp only [Board.number,Star.Bundle.cell_eq,Star.Bundle.generated]

end Access

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
