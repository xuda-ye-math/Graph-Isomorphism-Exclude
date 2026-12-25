module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Number

@[expose] public section

/-! # Build each action column by left multiplication of inverse representatives -/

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

namespace Domain
variable (d : Domain) {H : Type} [Group H] (f : H →* d.G)

theorem forward (g : H) (j : d.row) :
    (d.S.action d.D f).toPerm g j = d.label (f g * d.rep j) := by
  rw [RightAction.toPerm_apply]
  calc
    _ = (d.S.action d.D f).act (d.label (d.rep j)) g⁻¹ := by rw [d.read]
    _ = _ := by rw [label,label,Star.Node.move,map_inv,mul_inv_rev]

end Domain

variable {d : α → Domain}
namespace Readable
variable (h : Readable Γ d)
include h

variable {H : α → Type} [∀ i, Group (H i)] (f : ∀ i, H i →* (d i).G)
    (g : ∀ i, H i) (hg : Scan.Table Γ (fun i => (d i).act (f i (g i))))
include hg

theorem forward (j : ∀ i, (d i).row) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (((d i).S.action (d i).D (f i)).toPerm (g i) (j i)).val) := by
  have w : Scan.Table Γ (fun i => (d i).act (f i (g i) * (d i).rep (j i))) := by
    apply Word.congr (hg.mul (h.rep j hj) h.size)
    intro i
    simp only [map_mul]
  exact (h.label _ w).congr (fun i => congrArg Fin.val ((d i).forward _ _ _).symm)

theorem column : Scan.Table Γ (fun i => ((d i).S.action (d i).D (f i)).toPerm (g i)) := by
  let n := fun i => (d i).size
  exact Scan.table h.count ((h.lift n).forward (fun i => f i.1) (fun i => g i.1)
    (Word.liftFin hg n) Sigma.snd (Num.finIndex Γ n))

end Readable

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
