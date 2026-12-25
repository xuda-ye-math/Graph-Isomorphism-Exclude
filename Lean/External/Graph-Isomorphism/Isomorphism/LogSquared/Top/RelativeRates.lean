module

public import Isomorphism.LogSquared.Top.RelativeService
public import GIReduce.Bound.LogSquared.TerminalEntry.LeafPrice

@[expose] public section

/-!
# Work and request exponents for a complete terminal comparison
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

open Track.Cost
def fullWork (e : ℕ) (r : Rates) (w b : ℕ) :=
  power e * 7 + (power e * 257 + topWork r w b (workRate e r w b) + 1)

def fullCalls (e : ℕ) (r : Rates) (w : ℕ) :=
  power e * 6 + topCalls r w (callRate e r w)

def totalWork (e : ℕ) (r : Rates) (w b : ℕ) :=
  TerminalEntry.exponent e + fullWork e r w b + 1

variable (j : Internal d) (e : ℕ) (r : Rates) (w b : ℕ)

theorem full_priced :
    VectorEntry.size j e ^ 7 * (VectorEntry.size j e ^ 257 +
      workFee j (topWork r w b (workRate e r w b))) ≤ workFee j (fullWork e r w b) := by
  have hx := (size_power j e).le.trans (Focused.Early.below _ _)
  exact mulWork (LogSquaredBudget.power hx 7)
    (sumWork (LogSquaredBudget.power hx 257) le_rfl)

theorem full_counted :
    VectorEntry.size j e ^ 6 * limit j (topCalls r w (callRate e r w)) =
      limit j (fullCalls e r w) := by
  rw [size_power,fullCalls]
  unfold Cost.limit
  rw [pow_add,pow_mul]

set_option exponentiation.threshold 32768 in
theorem total_priced :
    VectorEntry.size j e ^ 32768 + workFee j (fullWork e r w b) ≤
      workFee j (totalWork e r w b) := sumWork (TerminalEntry.paid j e) le_rfl

end GI.LogSquared.Wide.Top.RelativeLeaf
end
