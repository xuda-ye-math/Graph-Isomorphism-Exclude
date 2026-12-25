module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Renumber

@[expose] public section

/-! # Transporting the retained factor numbers -/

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

theorem move_index (a : ∀ i, Family.index (p i) (y i)) (ha : Num Γ (fun i => (a i).val))
    (g : ∀ i, (Work.inner (p i) (y i)).H)
    (hg : Scan.Table Γ (fun i => (Work.localScope (p i) (y i)).base.action (g i))) :
    Num Γ (fun i => ((Family.action (p i) (y i)).toPerm (g i) (a i)).val) := by
  have r : Scan.Table Γ (fun i => (Work.localScope (p i) (y i)).base.action (g i)⁻¹) :=
    Word.congr (hg.inv h.size) fun i =>
      congrArg (Codec.permutation (p i).x.s).put (map_inv _ (g i)).symm
  apply restore_index h
  apply (locate h (fun i => Family.old (p i) (y i) (a i)) (former h a ha)
    (fun i => (g i)⁻¹) r).congr
  intro i
  exact congrArg Fin.val (Factors.equivariant (Family.act (p i) (y i))
    (Family.parts (p i) (y i)) (a i) (g i)⁻¹).symm

theorem column_index (g : ∀ i, (Work.inner (p i) (y i)).H)
    (hg : Scan.Table Γ (fun i => (Work.localScope (p i) (y i)).base.action (g i))) :
    Scan.Table Γ (fun i => (Family.action (p i) (y i)).toPerm (g i)) := by
  let n := fun i => (Family.live (p i) (y i)).length
  have s := h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  exact Scan.table (survivors h).count (move_index s Sigma.snd (Num.finIndex Γ n)
    (fun i => g i.1) (Word.liftFin hg n))

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
