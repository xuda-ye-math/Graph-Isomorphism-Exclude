module

public import Isomorphism.LogSquared.RelativeRAM.Power.Path

@[expose] public section

/-! # Shorten the terminal cell even for the empty route -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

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
variable {y : α → Fiber} {V : α → ℕ} {u : ∀ i, Trail (y i) (V i)}

theorem PathData.follow (h : PathData Γ u) (w : Word Γ (fun i => (u i).word)) :
    Plays Γ (fun i => (y i).X.log (u i).solve) (fun i => (y i).result (u i).solve) := by
  apply (h.loop w).finish
  intro β f raw
  choose z hz hv using fun i => ((u (f i)).last.terminal (u (f i)).stopped).2
  have s := h.env.coord.size.reindex f
  let zero := fun _ : β => (0 : Fin 1)
  have t := Num.const (Γ.reindex f) 0
  have a := Focus.grid_cell (R := fun i => (y (f i)).D.base) (M := z)
    s (Num.const _ 1) (raw.congr hz) zero zero t t
  apply (GI.Quartic.TableRAM.shrinkWord (fun i => (y (f i)).D.base)
    (fun i => z i 0 0) s a).congr
  intro i
  exact congrArg (y (f i)).reply (((u (f i)).same (u (f i)).h).trans (hv i)).symm

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
