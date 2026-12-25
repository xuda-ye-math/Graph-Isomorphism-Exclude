module

public import Isomorphism.LogSquared.TowerRAM.TopLink

@[expose] public section

/-! # All three top requests use the original table provider -/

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

namespace Upper
variable {t : Setup} (u : Upper t)


open Equations

theorem root_seen : u.route.Exchanges := by
  intro I hi
  have b := hi.trans (rows_fit t.j t.weak)
  exact ⟨b,(headCapacity t.main t.y t.space u.top).fits
    (head u.T (Early.letters t.R)) I b,rfl⟩

theorem outer_seen : u.link.board.Exchanges := by
  intro I hi
  have b := hi.trans ((Nat.pow_le_pow_left (VectorRoute.within u.small le_rfl) 14).trans
    (rows_fit t.j t.weak))
  exact ⟨b,(headCapacity t.main t.y t.space u.top).fits
    (head (u.Z.frame.available u.Z.bounded) (Early.letters t.R)) I b,rfl⟩

theorem inner_seen : u.link.leaf.Exchanges := by
  intro I hi
  have b := hi.trans (Top.packet t.j t.hr)
  exact ⟨b,(headCapacity t.main t.y t.space u.lastTop).fits
    (head u.image (Early.letters t.R)) I b,rfl⟩

end Upper

end GI.LogSquared.Wide.Wire.TowerPlay
end
