module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightClose

@[expose] public section

/-! # Identify the generator at each heavy site in the original point numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

variable (a : PointBoard)
abbrev action := a.fullAction.comp (assignment a.D)

theorem faithful : Function.Injective (action a) :=
  a.full_faithful.comp ((heavyCore a.D).subtype_injective.comp (coordinates a.D).symm.injective)

theorem single (i : Heavy a.A a.w a.u) (g : component a.D i) :
    assignment a.D (Pi.mulSingle (M := component a.D) i g) =
      a.D.lifted.single i.val (a.D.encode _ g) := by
  apply Subtype.ext
  refine Wreath.ext (funext fun y => ?_) rfl
  let m := Pi.mulSingle (M := component a.D) i g
  change GI.LogSquared.Positions.Mixed.Chart.baseAt a.D (fun k => a.D.encode _ (m k)) y =
    Pi.mulSingle (M := fun _ => a.D.Base) i.val (a.D.encode _ g).val y
  by_cases e : y = i.val
  · subst y
    simp only [GI.LogSquared.Positions.Mixed.Chart.baseAt,dite_eq_left i.property,m,Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne e,GI.LogSquared.Positions.Mixed.Chart.baseAt]
  split
  · next hy =>
      have h : (⟨y,hy⟩ : Heavy a.A a.w a.u) ≠ i := fun t => e (congrArg Subtype.val t)
      rw [show m ⟨y,hy⟩ = 1 from Pi.mulSingle_eq_of_ne h _,map_one]
      rfl
  rfl

def atSite (z : a.X) :=
  (a.coverAt z).map fun g => a.fullAction (a.D.lifted.single z g)

theorem labels :
    (GI.LogSquared.Positions.Mixed.Chart.productGenerators a.D).map (action a) =
      (heavyOrder a.D).flatMap fun i => atSite a i.val := by
  rw [GI.LogSquared.Positions.Mixed.Chart.productGenerators,List.map_flatMap]
  apply congrArg (fun f => (heavyOrder a.D).flatMap f)
  funext i
  unfold atSite coverAt Atlas.atColor
  erw [List.map_map,List.map_map]
  exact List.map_congr_left fun g _ => congrArg a.fullAction (single a i g)

end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
