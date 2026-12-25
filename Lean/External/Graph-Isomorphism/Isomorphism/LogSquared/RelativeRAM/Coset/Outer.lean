module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Pairs

@[expose] public section

/-! # All outer labels of the actual source tag from its child subgroup test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay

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

abbrev outer (t : Tag) : Domain :=
  ⟨t.group,inferInstance,t.k,t.project,t.img,t.S.part⟩

variable {t : α → Tag}

theorem read_outer (h : Screen Γ t) : Readable Γ (fun i => outer (t i)) := by
  refine ⟨h.size,h.images,?_⟩
  intro β Δ e inc g hg
  exact h.test inc g hg

theorem build_profile (h : TagData Γ t) (s : Screen Γ t)
    (l : Layout Γ (fun i => (t i).blank)) : Profile Γ t := by
  have k := read_outer s
  refine ⟨l,k.count,?_,k.origin⟩
  exact k.batch (fun i => (t i).D.base) (fun i => (t i).child.action.toPerm.rangeRestrict)
    h.data.coord.size h.columns

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
