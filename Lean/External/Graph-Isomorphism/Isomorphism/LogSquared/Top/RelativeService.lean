module

public import Isomorphism.LogSquared.Top.RelativePrice
public import GIReduce.Bound.LogSquared.TerminalEntry.Principal

@[expose] public section

/-!
# Uniform principal service with a polynomial bound on requests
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

open GI.FiniteAlgebra.Transport Focused
variable {l h q : ℕ} {A : Relative N l h q} {C : Split.Cyclic A.top.ker d l}
    (S : A.LiftList C) (main : GI.CFSG) (path : Track.Reaches R e A.profile)
    (hn : N.Bounds (VectorEntry.size j e))
    (W Q : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) {z : ℕ} (hf : z ≤ Cost.workFee j b)
    (hl : TerminalEntry.tablePower e ≤ w) (ht : required e ≤ w)

def service (covers : CoverFacts) (polar : PolarFacts) (k : ℕ) :
    TerminalEntry.PrincipalAt R (Early.rules e w W Q) w u (VectorEntry.size j e)
      (Cost.workFee j (workRate e r w b)) (Cost.limit j (callRate e r w)) N A.denote := by
  intro M i hm src hs hp
  exact VectorRoute.raise
    (install S main path hn W Q hw hu he r hd hf hl ht i hm src hs hp covers polar k)
    (priced e r w hf) (counted j e r w).le

end GI.LogSquared.Wide.Top.RelativeLeaf
end
