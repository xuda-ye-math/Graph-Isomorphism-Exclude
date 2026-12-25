module

public import Isomorphism.LogSquared.CoordinateRAM.PointAllCells

@[expose] public section

/-! # Use actual row navigation and return only the remaining stationary query -/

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
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape


def ReadsStationary : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    Branch.Stationary Γ (fun b => branch (y b) (i b)) (fun b => (y b).act)

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (u : PermList Γ (fun i => cutRows (y i) (r i)))

include h hr u in
theorem navigate : Branch.Navigates Γ (fun i => branch (y i) (r i)) (fun i => (y i).act) := by
  intro x hx
  have q := navigation h r hr x hx u
  dsimp only [travel,drive,Branch.travelBy] at q ⊢
  with_reducible_and_instances exact q

theorem products (st : ReadsStationary) : ReadsProducts := by
  intro α Γ y h l i hi u
  unfold ReadsStationary at st
  with_reducible_and_instances
    refine Branch.allCells (b := fun j => branch (y j) (i j))
      (fun j => (y j).act) h.data.degree (selected h i hi) ?_ ?_ (sourceTable h i u)
    · intro β Δ e inc
      exact navigate (h.pull e inc) (fun j => i (e j)) (hi.weaken inc) (pullCut i u inc)
    · intro β Δ e inc
      exact st _ (h.pull e inc) (l.pull e inc) (fun j => i (e j)) (hi.weaken inc)
        (pullCut i u inc)

theorem recoverFixed (st : ReadsStationary) (o : ReadsObserved) : Renders :=
  recoverTables (products st) o

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
