module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Boards

@[expose] public section

/-! # The bottom row and the original factor behind a tag -/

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
variable {v : α → Diagram}
namespace Raw
variable (h : Raw Γ v)
include h

theorem bottom : LabelScheme.Parents Γ (fun i => ((v i).F.bottom (v i).ρ).parent) := by
  let n := fun i => (node (v i) 0).count
  have b := h.nodes (Num.const _ 0)
  have w := (b.lift n).rep Sigma.snd (Num.finIndex Γ n)
  apply Focus.vector_word (c := fun _ => Codec.nat)
    (v := fun i j => (((v i).F.bottom (v i).ρ).parent j).val) b.count
  apply Num.put
  apply (row_of w).congr
  intro i
  let z := (node (v i.1) 0).rep i.2
  exact congrArg Fin.val (((v i.1).F.base_cell (v i.1).ρ z.1 z.2).symm.trans
    (congrArg ((v i.1).F.baseRow (v i.1).ρ) ((node (v i.1) 0).read i.2)))

theorem marked (j : ∀ i, Fin (v i).k) (hj : Num Γ (fun i => (j i).val))
    (a : ∀ i, ((v i).F.tags (v i).ρ (j i).val).Index) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => (RelativeCosetPlay.Input.slot (v i) (j i) (a i)).val) := by
  let z := fun i => (tag (v i) (j i).val).rep (a i)
  have w := key_of ((h.tags hj).rep a ha)
  apply (pair_slot (k := fun i => (v i).k) (j := fun i => (j i).val)
    (a := fun i => (z i).1.val) w).congr
  intro i
  have r := ((v i).F.mark_cell (v i).ρ (z i).1 (z i).2).symm.trans
    (congrArg ((v i).F.mark (v i).ρ) ((tag (v i) (j i).val).read (a i)))
  exact congrArg (fun t => (Star.Flags.slot t).val) r

end Raw

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
