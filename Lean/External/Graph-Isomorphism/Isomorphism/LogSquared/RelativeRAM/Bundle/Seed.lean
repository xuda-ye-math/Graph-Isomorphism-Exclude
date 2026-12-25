module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Assemble

@[expose] public section

/-! # Reading the unfiltered family and its conjugate generators -/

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
variable {p : α → Problem} {y : ∀ i, RelativeFactorPlay.Request (p i)}
    (h : RelativeFactorPlay.Data Γ p y)
include h

theorem row_action :
    LabelScheme.Actions Γ (fun i => (Work.localScope (p i) (y i)).base)
      (fun i => (Work.part (p i) (y i)).action) :=
  ⟨h.size,h.degree,h.nested⟩

theorem original_count : Num Γ (fun i => (Work.seed (p i) (y i)).reps.length) :=
  h.seeded.reps.count.congr fun _ => List.length_map _

theorem position (a : ∀ i, (Work.seed (p i) (y i)).Index)
    (ha : Num Γ (fun i => (a i).val)) :
    Scan.Table Γ (fun i => (p i).x.D.base.action ((Work.seed (p i) (y i)).pos (a i))) :=
  Atom.Probe.get (l := fun i => (Work.seed (p i) (y i)).reps)
    (f := fun i => (p i).x.D.base.action) h.seeded.reps h.size (i := a) ha

theorem conjugate_list (a : ∀ i, (Work.seed (p i) (y i)).Index)
    (ha : Num Γ (fun i => (a i).val)) :
    PermList Γ (fun i => (Factors.lists (Work.seed (p i) (y i)) (a i)).map
      (Work.localScope (p i) (y i)).base.action) := by
  apply Word.congr (h.seeded.root.conjugates ((position h a ha).inv h.size) h.size)
  intro i
  simp only [Factors.lists,List.map_map,Function.comp_def]
  apply congrArg (Codec.permutation _).list.put
  change _ = List.map (fun g : (Work.part (p i) (y i)).acting => (p i).x.D.base.action g.val)
    (List.map (fun x => Factors.up (Work.part (p i) (y i))
      (((Work.part (p i) (y i)).move ((Work.seed (p i) (y i)).pos (a i))) x))
      (Work.seed (p i) (y i)).gens)
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  change _ = (p i).x.D.base.action (((Work.seed (p i) (y i)).pos (a i))⁻¹ * x.val *
    (((Work.seed (p i) (y i)).pos (a i))⁻¹)⁻¹)
  rw [map_mul,map_mul,map_inv,map_inv,map_inv]
  rfl

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
