module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutReader

@[expose] public section

/-! # Record the original source and samples of a scheduled table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

namespace BranchPlan

structure Stored {a : PointBoard} [Fintype a.I] {r : ℕ} (d : a.BranchPlan r) where
  F : Type
  V : Type
  [field : Field F]
  [group : AddCommGroup V]
  [space : Module F V]
  model : LineModel a.A F V
  left : V
  right : V
  src : Source a.D model d.layout a.s left right
  exactTable : ∀ t, d.table t = a.savedCells model d.layout left right src t

attribute [instance] Stored.field Stored.group Stored.space

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    (u : ∀ i, Stored (d i))

def ReadsSections (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ t : ∀ i, (x (e i)).upper, (∀ i, t i ∈ (x (e i)).representatives) →
    Scan.Table Δ (fun i => (x (e i)).faithfulAction (t i)) →
    PermList Δ (fun i => ((x (e i)).initialList (d (e i)).layout.slots).map
      (x (e i)).stabilizerAction) →
    SectionReader (x := fun i => x (e i)) (fun i => (u (e i)).model)
      (fun i => (d (e i)).layout) (fun i => (u (e i)).left) (fun i => (u (e i)).right)
      (fun i => (u (e i)).src) t Δ

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
