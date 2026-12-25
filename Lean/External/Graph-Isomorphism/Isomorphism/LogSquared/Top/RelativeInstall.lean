module

public import Isomorphism.LogSquared.Top.RelativePrincipal

@[expose] public section

/-!
# Principal transport on subframes of the original terminal action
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
    {M : GI.Vector.Affine.Frame.{0,0} p P d} (i : Subframe N A.denote M)
    (hm : M.Bounds (VectorEntry.size j e)) (src : Sourced M.action (VectorEntry.size j e))
    (hs : M.action.Simple) (hp : 0 < M.dimension)

def callsAt (j : Internal d) (e : ℕ) (r : Rates) (w : ℕ) :=
  VectorEntry.size j e ^ 13 * Cost.limit j (Hierarchy.exponent r w 0)

def workAt (j : Internal d) (e : ℕ) (r : Rates) (w b z : ℕ) :=
  principalWork (VectorEntry.size j e) d z (Cost.workFee j (Hierarchy.exponent r w b))

def install (covers : CoverFacts) (polar : PolarFacts) (k : ℕ) :
    Linear M R (Early.rules e w W Q) w u (workAt j e r w b z) (callsAt j e r w) :=
  principal (TerminalEntry.atOrigin S main path hn (TerminalEntry.adequate hl) W Q hw hu he r hd hf)
    i hm src (packet j ht) covers main polar z (TerminalEntry.table_bound hl)
    ⟨S.relations,S.relations_exact,S.relations_length⟩ (TerminalEntry.size_degree j e) k hs hp

end GI.LogSquared.Wide.Top.RelativeLeaf
end
