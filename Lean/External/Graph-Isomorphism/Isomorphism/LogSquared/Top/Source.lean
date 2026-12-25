module

public import GIReduce.Bound.LogSquared.VectorRoute.Network
public import Isomorphism.LogSquared.RowTable

@[expose] public section

/-!
# Obtaining the numerical slot allowance without extracting a source witness
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top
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

variable (D : N.Chief) (main : GI.CFSG)

include main in
omit [DecidableEq P] in
theorem slots (ho : Chief.FromCover N n) (hn : n ≤ m) :
    slotProduct D ^ LocalBudget.exponent ≤ m ^ sourcePower := by
  obtain ⟨l,hl,H,⟨S⟩⟩ := ho
  have hb := D.active_index S H.subtype H.subtype_injective main.factors
  rw [Nat.card_fin] at hb
  have hx : slotProduct D ≤ m ^ (4*GI.CFSG.Scale.outerPower*(257+GI.CFSG.Scale.outerPower)) :=
    hb.trans (Nat.pow_le_pow_left (hl.trans hn) _)
  exact (Nat.pow_le_pow_left hx LocalBudget.exponent).trans_eq (Nat.pow_mul _ _ _).symm


end GI.LogSquared.Wide.Top
end
