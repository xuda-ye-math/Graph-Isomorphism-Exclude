module

public import GIReduce.Bound.LogSquared.VectorRoute.Setup
public import GIReduce.Vector.Affine.Quartic.Charge

@[expose] public section

/-!
# Pricing just the chief scans for a homogeneous vector leaf

Both projected vector services consume the final restriction and its
chief series. The independent packing pass is unnecessary for these
services. Count every restart, including all unfinished scans.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorRoute

open GI.Vector.Affine.Frame

variable {d p n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

theorem scan_charge (h : N.Bounds n) (L : Chief.Descent N) :
    L.charge ≤ LogSquaredBudget 0 33 n d :=
  (L.charge_bound h).trans ((Nat.pow_le_pow_left (Nat.le_add_right n 2) 33).trans
    (GI.LogSquared.Exact.ordinary n d 33))

end GI.LogSquared.Wide.VectorRoute
end

