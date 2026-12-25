module

public import GIReduce.Bound.LogSquared.OrbitCell.Leaf

@[expose] public section

/-!
# Both the original row table and the restricted vector table are local
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OrbitCell
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}


open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w)


def tables (hg : GammaHat d N.G) (hn : n ≤ Cost.extent j e ^ 130)
    (hl : Fintype.card P ≤ Early.letters R) :
    Equations.Service (N := N) (N.available hg) R (Early.rules e w A C) w u (n^12)
      (Cost.workFee j (Hierarchy.exponent r w b)) (Cost.limit j (Hierarchy.exponent r w 0)) :=
  fun x hx => localMatch main (N.available hg) hl y (Early.ready R A C hw hu)
    (Hierarchy.atOrigin fee main he r (show 5 ≤ d from hd) hf) x
    (hx.trans ((Nat.pow_le_pow_left (within hn le_rfl) 14).trans (rows_fit j hr)))



variable {M : GI.Vector.Affine.Frame.{0,0} p (Fin s) d}
def original (T : Numbered d s M.G) (hl : s ≤ Early.letters R) :
    Equations.Service (N := M) T R (Early.rules e w A C) w u (rowsBound j e)
      (Cost.workFee j (Hierarchy.exponent r w b)) (Cost.limit j (Hierarchy.exponent r w 0)) :=
  fun x hx => localMatch main T hl y (Early.ready R A C hw hu)
    (Hierarchy.atOrigin fee main he r (show 5 ≤ d from hd) hf) x (hx.trans (rows_fit j hr))


end GI.LogSquared.Wide.OrbitCell
end
