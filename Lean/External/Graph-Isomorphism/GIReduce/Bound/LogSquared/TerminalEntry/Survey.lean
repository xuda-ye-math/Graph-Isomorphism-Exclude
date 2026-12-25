module

public import GIReduce.Bound.LogSquared.TerminalEntry.GridCost
public import GIReduce.Bound.LogSquared.VectorRoute.Setup

@[expose] public section

/-!
# A single survey and one checked table after the batch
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

open GI.Tables Terminal
variable {L : Type} [Group L] {μ : N.G →* L} {M : GI.Vector.Affine.Frame.{0,0} p P d}
open Terminal.Principal Equations
variable {n bound a b : ℕ} (T : TablesAt R c l t n bound work calls N μ)
    (D : Descent.Denominator N μ) (i : Subframe N μ M) (hz : M.Bounds n)
    (hc : Principal.size.eval (Scales.mk d).P n ≤ bound)
    {k : ℕ} (Z : Central.Survey.Ledger M k M.dimension)
    (B : Linear (Central.Survey.last Z).child R c l t a b)

open Central.Survey

def overhead (n : ℕ) := setup Z + validation (last Z) n

def fromSurvey (hs : M.action.Simple) :
    Linear M R c l t (overhead Z n + (M.dimension^2*a + work)) (M.dimension^2*b + calls) :=
  recover T D i hz hc (last Z) B hs (overhead Z n)

private theorem combine {x y a b q : ℕ}
    (hx : x ≤ LogSquaredBudget a b n d) (hy : y ≤ n^q) :
    x + y ≤ LogSquaredBudget (a+0) (b+q+1) n d :=
  LogSquaredBudget.sum hx (hy.trans
    ((Nat.pow_le_pow_left (Nat.le_add_right n 2) _).trans (GI.LogSquared.Exact.ordinary n d q)))

include hz in
theorem overhead_bound (hd : d ≤ n) :
    overhead Z n ≤ LogSquaredBudget (GI.LogSquared.Affine.setupA+0)
      (VectorRoute.setupPower GI.LogSquared.Affine.setupB + 269 + 1) n d :=
  combine (VectorRoute.survey_charge hz Z) (validation_bound (last Z) hz hd)

end GI.LogSquared.Wide.TerminalEntry
end
