module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixScale

@[expose] public section

/-! # The frame roster fits a fixed power of the paid square-width allowance -/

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
open GI.RAM.ShortRead PrefixRead
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

variable (a : PointBoard)

abbrev vectorList := frameVectors a.D (Main a.D).subtype (main_names a.D)
abbrev formList := frameForms a.D (Main a.D).subtype (main_names a.D)
abbrev bookList := roster a.D (Main a.D).subtype (main_names a.D)

theorem frameCount {r d m : ℕ} (L : LinearLayout a.A a.w a.u r a.p)
    (hm : 2 ^ (r^2) ≤ m) (hd : d ≤ 4*r) :
    (GI.LogSquared.Positions.Pairs.scan a.vectorList.rows a.formList.rows d).length ≤ m^16 := by
  have hn : Fintype.card (Heavy a.A a.w a.u) ≤ 2^r :=
    (Fintype.card_subtype_le _).trans (L.slots.trans ((Nat.le_add_right a.u 2).trans
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) L.cutoff))))
  let _ : ∀ i, Finite ((heavy a.D (Main a.D).subtype (main_names a.D)).E i) :=
    fun i => (heavy_finite a.D (Main a.D).subtype (main_names a.D) i).finite
  have e := GI.LogSquared.Positions.Named.Catalogue.size a.bookList (GI.LogSquared.Positions.Mixed.Chart.width a.D
    (Main a.D).subtype (main_names a.D) L) hn d
  refine e.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans
    ((pow_mul 2 (r^2) 16).le.trans (Nat.pow_le_pow_left hm 16)))
  refine (Nat.mul_le_mul_left _ hd).trans ?_
  have hr := L.width
  nlinarith

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
