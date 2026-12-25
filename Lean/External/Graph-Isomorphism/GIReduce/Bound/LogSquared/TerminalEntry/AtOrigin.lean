module

public import GIReduce.Bound.LogSquared.TerminalEntry.Tables

@[expose] public section

/-!
# The relative table bound at the original frame
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
open Focused

open GI.Tables Track.Cost
variable (main : GI.CFSG) (path : Track.Reaches R e A.profile)
    (hn : N.Bounds (VectorEntry.size j e)) (hl : required e ≤ l)
    (W Q : Monomial) (hw : Early.required e ≤ l) (hu : Early.sources e l ≤ t)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ l+1)
    (r : Rates) (hd : 5 ≤ d) {fee b : ℕ} (hf : fee ≤ workFee j b)

include S main path hn hl hw hu he hd hf in
def atOrigin : TablesAt R (Early.rules e l W Q) l t (VectorEntry.size j e)
    (Origin.size j l l) (workFee j (Hierarchy.exponent r l b))
    (limit j (Hierarchy.exponent r l 0)) N A.denote :=
  tables (gateway S main path hn hl W Q hw hu) fee main he r hd
    (envelope hn hl R W Q hw hu) (Hierarchy.priced fee r hf l).1
    (Hierarchy.priced fee r hf l).2 _

end GI.LogSquared.Wide.TerminalEntry
end
