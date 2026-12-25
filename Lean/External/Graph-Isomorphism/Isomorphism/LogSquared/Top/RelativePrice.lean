module

public import Isomorphism.LogSquared.Top.RelativeInstall

@[expose] public section

/-!
# Separating squared-logarithmic work from polynomial requests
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
def scanRate (e : ℕ) :=
  rate e (GI.LogSquared.Affine.setupA + 0) (VectorRoute.setupPower GI.LogSquared.Affine.setupB + 269 + 1)

def cellRate (e : ℕ) := rate e (entryA scalarCoefficient) (entryB scalarCoefficient tracePower)

def workRate (e : ℕ) (r : Rates) (w b : ℕ) :=
  scanRate e + (power e * 13 + (b + cellRate e + 1 + Hierarchy.exponent r w b + 1)) + 1

def callRate (e : ℕ) (r : Rates) (w : ℕ) := power e * 13 + Hierarchy.exponent r w 0

theorem sumWork {x y : ℕ} (hx : x ≤ workFee j a) (hy : y ≤ workFee j b) :
    x + y ≤ workFee j (a+b+1) :=
  (LogSquaredBudget.sum hx hy).trans (Cost.embed (Nat.le_succ _) le_rfl)

theorem mulWork {x y : ℕ} (hx : x ≤ workFee j a) (hy : y ≤ workFee j b) :
    x * y ≤ workFee j (a+b) := LogSquaredBudget.product hx hy

theorem priced (e : ℕ) (r : Rates) (w : ℕ) {z : ℕ} (hz : z ≤ workFee j b) :
    workAt j e r w b z ≤ workFee j (workRate e r w b) := by
  have hn := (size_power j e).le.trans (Focused.Early.below j (power e))
  have hx : inspection (VectorEntry.size j e) d ≤ workFee j (scanRate e) :=
    reprice j e _ _
  have hc : fee (VectorEntry.size j e) d ≤ workFee j (cellRate e) := reprice j e _ _
  exact sumWork hx (mulWork (LogSquaredBudget.power hn 13)
    (sumWork (sumWork hz hc) (le_refl (workFee j (Hierarchy.exponent r w b)))))

theorem counted (j : Internal d) (e : ℕ) (r : Rates) (w : ℕ) :
    callsAt j e r w = limit j (callRate e r w) := by
  rw [callsAt,size_power,callRate]
  unfold Cost.limit
  rw [pow_add,pow_mul]

end GI.LogSquared.Wide.Top.RelativeLeaf
end
