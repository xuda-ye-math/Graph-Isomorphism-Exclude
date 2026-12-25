module

public import GIReduce.Bound.LogSquared.Synchronized.Install
public import Isomorphism.LogSquared.GuardRAM.Residual
public import Isomorphism.LogSquared.GuardRAM.Attachment

@[expose] public section

/-! # Synchronizing the reachable vector attachment calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
open Stages Track.Cost
variable {d e a b w u p m : ℕ} {j : Internal d} {R : Frame j}
    (main : GI.CFSG) (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ workFee j b) (hd : 5 ≤ d)
    (hwk : Hierarchy.comparisonWork r e w a b ≤ p)
    (hcl : Hierarchy.comparisonCalls r e w ≤ m)

theorem clean_install :
    VectorEntry.Clean (R := R) (install main A C hw hu fee r he hf hd hwk hcl) := by
  intro x go f
  dsimp only [install,Wide.Action.widen]
  apply VectorEntry.FullAttachment.only_action

end GI.LogSquared.Wide.Synchronized
end
