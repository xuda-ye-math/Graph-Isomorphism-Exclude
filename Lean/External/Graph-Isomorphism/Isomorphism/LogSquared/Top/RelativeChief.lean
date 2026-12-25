module

public import Isomorphism.LogSquared.Top.RelativeSize
public import GIReduce.Bound.LogSquared.TerminalEntry.Tables

@[expose] public section

/-!
# Homogeneous comparisons at the actual restricted subgroup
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

variable {L : Type} [Group L] {μ : N.G →* L}
    {M : GI.Vector.Affine.Frame.{0,0} p P d}
    (T : TerminalEntry.TablesAt R c w u n m work calls N μ)
    (i : Subframe N μ M) (hb : M.Bounds n) (src : Sourced M.action n)
    (h : room n ^ 14 ≤ m)
    (covers : CoverFacts) (main : GI.CFSG) (polar : PolarFacts) (z : ℕ)

def chief (D : M.Chief) : Linear M R c w u (z + fee n d + work) calls :=
  provide hb (prepare (μ.comp i.into) i.fixed D covers main polar hb src)
    (fun x hv hx => T i hb x hv (hx.trans h)) z

end GI.LogSquared.Wide.Top.RelativeLeaf
end
