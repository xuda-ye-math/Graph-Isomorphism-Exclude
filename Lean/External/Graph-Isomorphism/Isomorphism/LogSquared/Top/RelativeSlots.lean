module

public import Isomorphism.LogSquared.Top.Ledger
public import GIReduce.Bound.Enumeration.Ordinary.Source.Entries
public import Isomorphism.LogSquared.RowVisible

@[expose] public section

/-!
# The slot bound uses only the final simple section
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top.RelativeLeaf
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open scoped GI.LogSquared.Positions.Mixed.Chart

variable (D : N.Chief) (main : GI.CFSG)

include main in
omit [DecidableEq P] in
theorem sourced_slots (ho : Sourced N.action n) (hn : n ≤ m) :
    slotProduct D ^ LocalBudget.exponent ≤ m ^ sourcePower := by
  have := N.dimension_pos_iff.mp D.positive
  obtain ⟨S⟩ := ho.simple D.simple
  have hb := D.active_index S.origin S.perm S.faithful main.factors
  rw [Nat.card_fin] at hb
  have hx : slotProduct D ≤ m ^ (4*GI.CFSG.Scale.outerPower*(257+GI.CFSG.Scale.outerPower)) :=
    hb.trans (Nat.pow_le_pow_left (S.small.trans hn) _)
  exact (Nat.pow_le_pow_left hx LocalBudget.exponent).trans_eq (Nat.pow_mul _ _ _).symm

end GI.LogSquared.Wide.Top.RelativeLeaf
end
