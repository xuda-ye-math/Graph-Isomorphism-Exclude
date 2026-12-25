module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Slot

@[expose] public section

/-! # The exact filtered list and outer setup for every tag of a real diagram -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay
open GI.LogSquared.Wide.Wire.CosetPlay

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

variable {v : α → Diagram} (main : GI.CFSG) (r : ∀ i, Real (v i))
    (j : ∀ i, Fin (v i).k) (a : ∀ i, ((v i).F.tags (v i).ρ (j i).val).Index)
    (h : TagData Γ (fun i => (v i).tag (j i) (a i)))
    (n : Num Γ (fun i => (v i).n)) (scale : Num Γ (fun i => (v i).scale))
    (gens : PermList Γ (fun i => (Input.gens (v i) (j i) (a i)).map (v i).x.D.base.action))
include main r h n scale gens

theorem select : Screen Γ (fun i => (v i).tag (j i) (a i)) :=
  screen h (h.images (limit_num (v := v) n scale)
    (fun i => (v i).bound main (r i).genuine (j i) (a i)))
    (fun i => Input.gens (v i) (j i) (a i))
    (fun i => Input.inside (v i) (j i) (a i))
    (fun i => Input.part (v i) (j i) (a i) (r i)) gens

theorem select_small (b : ∀ i, Short ((v i).tag (j i) (a i))) :
    Profile Γ (fun i => (v i).tag (j i) (a i)) :=
  small h (select main r j a h n scale gens)
    (fun i => regular (r i) (j i) (a i)) b

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
