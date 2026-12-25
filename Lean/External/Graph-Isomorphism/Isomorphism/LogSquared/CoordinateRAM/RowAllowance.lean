module

public import Isomorphism.LogSquared.CoordinateRAM.RowStabilizer
public import Isomorphism.LogSquared.CoordinateRAM.NameAllowance

@[expose] public section

/-! # Changing the row search allowance preserves the whole ordered transcript -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

variable (y : ChiefJob) (i : Index y)

abbrev subgroupAt :=
  (Native.original y.D y.covers y.main (atRow y i)).limit y.covers y.main (orbits y.D)
abbrev allowance := Native.cap y.N.action.weight y.size
abbrev upper := Native.cap y.size y.size

private theorem monotone_cap {m n : ℕ} (h : m ≤ n) (k b : ℕ) :
    m^k * b ≤ n^k * b :=
  Nat.mul_le_mul_right b (Nat.pow_le_pow_left h k)

theorem allowance_le : allowance y ≤ upper y := by
  have hw : y.N.action.weight ≤ y.N.dimension := by
    rw [y.N.dimension_eq]
    exact y.N.action.weight_le
  exact monotone_cap (hw.trans (dimension y)) 458 (y.size ^ sourcePower)

theorem scanBound : (subgroupAt y i).index ≤ allowance y := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans
    (PreSource.combined y.D y.covers y.main (atRow y i) (slots y))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
