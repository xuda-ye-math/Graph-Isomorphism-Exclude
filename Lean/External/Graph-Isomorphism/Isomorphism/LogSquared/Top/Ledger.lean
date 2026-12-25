module

public import Isomorphism.LogSquared.Top.Prepare

@[expose] public section

/-!
# Transferring the full coordinate ledger to the original work allowance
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

def entryRate (e a b : ℕ) := a + (Child.sizePower e * rowPower * 3) * b

theorem transfer (h : m ≤ rowsBound j e) :
    LogSquaredBudget a b (m + rowsBound j e) d ≤ Cost.workFee j (entryRate e a b) := by
  have h₂ := (by decide : 2 ≤ 16).trans (lower j e).1
  have hw := Size.plus h₂ (Size.add h₂ (Size.one h) (Size.one (le_refl _))) (Size.one h₂)
  have hr : rowsBound j e ≤ Cost.workFee j (Child.sizePower e * rowPower) :=
    LogSquaredBudget.power (Cost.extent_paid j e) rowPower
  have ht := hw.trans (LogSquaredBudget.power hr 3)
  rw [LogSquaredBudget.scale]
  have ha : (Scales.mk d).P ^ a ≤ Cost.workFee j a := by
    rw [Cost.workFee,LogSquaredBudget.scale]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  exact LogSquaredBudget.product ha (LogSquaredBudget.power ht b)

variable (hg : GammaHat d N.G) (hb : N.Bounds n) (hn : n ≤ Cost.extent j e ^ 130)
    (x : N.VectorPair) (Q : Prepared j e hg x)


def rate (e v t : ℕ) := entryRate e (1024*v)
  (Row.polynomialPower*v + (132+widthPower)*2 + ScalarRates.overhead t)

theorem corrected (v t : ℕ) (h : m ≤ rowsBound j e) :
    correctedBudget d m (rowsBound j e) v t ≤ Cost.workFee j (rate e v t) := by
  unfold correctedBudget rate
  exact transfer h

open scoped GI.LogSquared.Positions.Mixed.Chart

include hb hn in
theorem charged : Q.cost ≤ Cost.workFee j (rate e scalarCoefficient tracePower) :=
  Q.bound.trans (corrected _ _ (weight.trans (hb.dimension.trans (within hn (by decide)))))

end GI.LogSquared.Wide.Top
end
