module

public import Isomorphism.LogSquared.TowerRAM.CellRoute

@[expose] public section

/-! # Reusing the same supplier on the original and restricted orbit actions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

namespace Cell
variable {t : Setup} (u : Cell t)


open Equations

theorem root_seen : u.route.Exchanges := by
  intro I hi
  have b := hi.trans (rows_fit t.j t.weak)
  exact ⟨b,(headCapacity (G := Unit) t.main t.y t.space (by simp)).fits
    (OrbitCell.fit u.T u.width) I b,rfl⟩

theorem outer_seen : u.link.board.Exchanges := by
  intro I hi
  have b := hi.trans ((Nat.pow_le_pow_left (VectorRoute.within u.small le_rfl) 14).trans
    (rows_fit t.j t.weak))
  exact ⟨b,(headCapacity (G := Unit) t.main t.y t.space (by simp)).fits
    (OrbitCell.fit (u.M.available u.T.classBound) u.degree) I b,rfl⟩

theorem inner_seen : u.link.leaf.Exchanges := by
  intro I hi
  have b := hi.trans (Top.packet t.j t.hr)
  exact ⟨b,(headCapacity (G := Unit) t.main t.y t.space (by simp)).fits
    (OrbitCell.fit u.image u.degree) I b,rfl⟩

end Cell

end GI.LogSquared.Wide.Wire.TowerPlay
end
