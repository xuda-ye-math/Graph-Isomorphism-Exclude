module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Small

@[expose] public section

/-! # Transfer the selected factor generators down to the child action -/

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

namespace Pure
variable (t : Tag) (l : List t.x.H) (hle : listGroup l ≤ t.σ.stabilizer t.a)

abbrev lifts := Service.liftList (t.σ.stabilizer t.a) l hle
abbrev image := (lifts t l hle).map t.child.action.toPerm

theorem source : (lifts t l hle).map t.D.base.action = l.map t.x.D.base.action := by
  calc
    _ = ((lifts t l hle).map (t.σ.stabilizer t.a).subtype).map t.x.D.base.action := by
      rw [List.map_map]
      rfl
    _ = _ := by rw [lifts,Service.liftList_map]

theorem generated : listGroup (image t l hle) =
    (t.child.action.toPerm.rangeRestrict.comp (Subgroup.inclusion hle)).range.map t.project := by
  rw [image,listGroup_map,lifts,Service.liftList_eq]
  ext g
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,⟨⟨a.val,ha⟩,rfl⟩,rfl⟩
  rintro ⟨_,⟨a,rfl⟩,rfl⟩
  exact ⟨Subgroup.inclusion hle a,a.property,rfl⟩

end Pure

variable {t : α → Tag}

theorem screen (h : TagData Γ t) (w : PermList Γ (fun i => (t i).imageRows))
    (l : ∀ i, List (t i).x.H) (hle : ∀ i, listGroup (l i) ≤ (t i).σ.stabilizer (t i).a)
    (part : ∀ i, (t i).part = ((t i).child.action.toPerm.rangeRestrict.comp
      (Subgroup.inclusion (hle i))).range)
    (source : PermList Γ (fun i => (l i).map (t i).x.D.base.action)) : Screen Γ t := by
  have act : LabelScheme.Actions Γ (fun i => (t i).D.base) (fun i => (t i).child.action) :=
    ⟨h.data.coord.size,h.count,h.columns⟩
  apply screen_of_gens h.count w (fun i => Pure.image (t i) (l i) (hle i))
  · apply act.transfer (fun i => Pure.lifts (t i) (l i) (hle i))
    exact Word.congr source fun i => congrArg (Codec.permutation _).list.put
      (Pure.source (t i) (l i) (hle i)).symm
  intro i
  rw [part]
  exact Pure.generated _ _ _

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
