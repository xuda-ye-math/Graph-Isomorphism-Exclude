module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Reps

@[expose] public section

/-! # Compute point numbers and the forward permutation of the right action -/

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
variable {d : α → Domain}
namespace Readable
variable (h : Readable Γ d)
include h

theorem label (g : ∀ i, (d i).G) (hg : Scan.Table Γ (fun i => (d i).act (g i))) :
    Num Γ (fun i => ((d i).label (g i)).val) := by
  let n := fun i => (d i).size
  have k := h.lift n
  have p := (k.equal (fun i => g i.1) (fun i => (d i.1).rep i.2) (Word.liftFin hg n)
    (k.rep Sigma.snd (Num.finIndex Γ n))).congr
    (fun i => congrArg (fun j => bit ((d i.1).label (g i.1) = j)) ((d i.1).read i.2))
  apply firstFin h.count (p := fun i j => (d i).label (g i) = j) p
    (fun i => (d i).label (g i)) (fun _ => rfl)
  intro i j hj e
  exact hj.ne (congrArg Fin.val e.symm)

theorem point (g : ∀ i, (d i).G) (hg : Scan.Table Γ (fun i => (d i).act (g i))) :
    Num Γ (fun i => ((d i).S.point (d i).D (g i)).val) := by
  have w : Scan.Table Γ (fun i => (d i).act (g i)⁻¹) := by
    apply Word.congr (hg.inv h.size)
    intro i
    simp only [map_inv]
  apply (h.label (fun i => (g i)⁻¹) w).congr
  intro i
  rw [Domain.label,inv_inv]

theorem origin : Num Γ (fun i => ((d i).S.point (d i).D 1).val) := by
  apply h.point
  apply Word.congr (Scan.Table.identity h.size)
  intro i
  simp only [map_one]

end Readable

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
