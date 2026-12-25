module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixLookup
public import Isomorphism.LogSquared.CoordinateRAM.PointReachedSplit
public import Isomorphism.LogSquared.CoordinateRAM.PointProductMeet

@[expose] public section

/-! # The reached product has a uniform intersection implementation -/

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

open GI.RAM.ShortRead
namespace BranchPlan

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    (u : ∀ i, Stored (d i)) (l : ∀ i, Reached (d i))

abbrev productService (i : α) :=
  onProduct (x i).D (x i).embedFixed (Reached.space (u i)) (u i).left
    (l i).k (d i).layout (x i).s

theorem prefixService (h : Lengths Γ x) (cap : JobTape.HasRoom Γ x) :
    PrefixRead.Service Γ (fun i => (l i).pairs (u i)) (productService u l) where
  width := h.total
  faithful i := (x i).full_faithful.comp (together_injective (x i).D
    (x i).embedFixed (Reached.space (u i)) (u i).left (l i).k)
  request := by
    intro β Δ e j q hl hr
    obtain ⟨m,hm,mb⟩ := cap
    exact (h.pull j).productMeet ⟨_,hm.weaken j,fun i => mb (e i)⟩
      (fun i => (d (e i)).layout) (fun i => (x (e i)).embedFixed)
      (fun i => (u (e i)).model) (fun i => (u (e i)).left) (fun i => (l (e i)).k) q hl hr

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
