module

public import Isomorphism.LogSquared.CoordinateRAM.PointLink
public import Isomorphism.LogSquared.CoordinateRAM.PointChecks

@[expose] public section

/-! # Determine the inverse outer action for every row generator -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
variable (u : PermList Γ (fun i => cutRows (y i) (r i)))

include h hr u

theorem generatorTest : Outer Γ (fun i => (branch (y i) (r i)).board) := by
  intro j hj k l hk hl
  let b := fun i => branch (y i) (r i)
  have p := selected h r hr
  have a := p.read k hk
  have d := p.read l hl
  have v := sourceTable h r u j hj
  with_reducible_and_instances
    exact readMatch h (fun i => (b i).source (j i)) v
      (fun i => (b i).z.origin ((b i).position (k i))) a.slot
      (fun i => (b i).z.origin ((b i).position (l i))) d.slot
      _ _ a.tag d.tag _ (fun i => (b i).read_move (j i) (k i) (l i))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
