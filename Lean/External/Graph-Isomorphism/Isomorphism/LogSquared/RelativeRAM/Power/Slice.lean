module

public import Isomorphism.LogSquared.RelativeRAM.Power.Turn

@[expose] public section

/-! # One intersection followed by a subgroup read on every reply -/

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
open GI.RAM.First.Quartic
variable {c : α → Cut}

namespace CutData
variable (h : CutData Γ c)
include h

variable (a b : ∀ i, (c i).row) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))
include ha hb

theorem play : Plays Γ (fun i => (c i).x.X.log ((c i).send (a i) (b i)))
    (fun i => (c i).y.result ((c i).send (a i) (b i))) := by
  let z := fun i => (c i).adjusted (a i) (b i)
  let v := fun i => (c i).x.X.output ((c i).meet (a i) (b i))
  have p := h.coord.meets h.phys (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩
    z (fun i => (c i).keep) (h.adjusted a b ha hb) h.keep
  apply Plays.congr (p.finish (v := fun i => (c i).y.reply ((c i).D.read (v i))) ?_)
    (fun i => ((c i).log (a i) (b i)).symm)
    (fun i => congrArg (c i).y.reply ((c i).result (a i) (b i)).symm)
  intro β f w
  have k := h.pull (Δ := Γ.reindex f) (e := f) ⟨id,fun _ _ => rfl⟩
  exact GI.Quartic.TableRAM.Primitive.Labelled.Clusters.Clip.reply k.action
    (fun i => (c (f i)).a) k.point (fun i => v (f i)) w

end CutData

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
