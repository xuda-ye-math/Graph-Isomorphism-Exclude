module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Leaf

@[expose] public section

/-! # Compute the parent of every coset by retaining its representative -/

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
variable (d : Domain) (U : Star.Node d.G)
abbrev upper : Domain := { d with S := U }

variable {H : Type} [Group H] (f : H →* d.G) (le : d.S.group ≤ U.group)
theorem parent_eq (j : d.row) :
    (d.S.above d.D U f le).parent j = (d.upper U).label (d.rep j) := by
  have e := d.S.above_point d.D U f le (d.rep j)⁻¹
  exact (congrArg (d.S.above d.D U f le).parent (d.read j).symm).trans e

end Domain

variable {d : α → Domain} {H : α → Type} [∀ i, Group (H i)]

theorem above (h : Readable Γ d) (U : ∀ i, Star.Node (d i).G)
    (f : ∀ i, H i →* (d i).G) (le : ∀ i, (d i).S.group ≤ (U i).group)
    (r : Readable Γ (fun i => (d i).upper (U i))) :
    Word Γ (fun i => legend ((d i).S.above (d i).D (U i) (f i) (le i))) := by
  let n := fun i => (d i).size
  have w := (h.lift n).rep Sigma.snd (Num.finIndex Γ n)
  apply r.count.put.append
  apply Focus.vector_word (c := fun _ => Codec.nat)
    (v := fun i j => (((d i).S.above (d i).D (U i) (f i) (le i)).parent j).val) h.count
  apply Num.put
  apply ((r.lift n).label (fun i => (d i.1).rep i.2) w).congr
  exact fun i => congrArg Fin.val ((d i.1).parent_eq (U i.1) (f i.1) (le i.1) i.2).symm

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
