module

public import GIReduce.Bound.LogSquared.VectorRoute.Leaf

@[expose] public section

/-!
# Supplying the vector table from the original frame
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorRoute
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w)

theorem within {n k : ℕ} (hn : n ≤ Cost.extent j e ^ 130) (hk : k ≤ 12) :
    n^k ≤ rowsBound j e := by
  have h := (Nat.pow_le_pow_left hn k).trans_eq (Nat.pow_mul _ _ _).symm
  exact h.trans (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le
    (j.min_measure.trans (Cost.room j e))) (by unfold rowPower; omega))

def tables (hg : GammaHat d N.G) (hn : n ≤ Cost.extent j e ^ 130)
    (hl : Nat.clog 2 (Nat.card N.G) ≤ y.frame.topLog) :
    Equations.Service (N := N) (N.available hg) R (Early.rules e w A C) w u (n^12)
      (Cost.workFee j (Hierarchy.exponent r w b)) (Cost.limit j (Hierarchy.exponent r w 0)) :=
  fun x hx => headMatch main y (Early.ready R A C hw hu) (N.available hg) hl
    (Hierarchy.atOrigin fee main he r (show 5 ≤ d from hd) hf) x
    (hx.trans ((Nat.pow_le_pow_left (within hn le_rfl) 14).trans (rows_fit j hr)))


end GI.LogSquared.Wide.VectorRoute
end
