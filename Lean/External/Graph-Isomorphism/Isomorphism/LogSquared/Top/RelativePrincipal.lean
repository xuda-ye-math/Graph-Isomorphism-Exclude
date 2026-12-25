module

public import Isomorphism.LogSquared.Top.RelativeChief
public import GIReduce.Bound.LogSquared.TerminalEntry.TableSize

@[expose] public section

/-!
# Relative principal transport with one homogeneous descent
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

open Central.Survey
variable {L : Type} [Group L] {μ : N.G →* L}
    {M : GI.Vector.Affine.Frame.{0,0} p P d}
    (T : TerminalEntry.TablesAt R c w u n m work calls N μ)
    (i : Subframe N μ M) (hb : M.Bounds n) (src : Sourced M.action n)
    (h : room n ^ 14 ≤ m)
    (covers : CoverFacts) (main : GI.CFSG) (polar : PolarFacts) (z : ℕ)
    (hc : Principal.size.eval (Scales.mk d).P n ≤ m)
    (den : Descent.Denominator N μ) (hdn : d ≤ n)

def inspection (n d : ℕ) :=
  LogSquaredBudget (GI.LogSquared.Affine.setupA + 0)
    (VectorRoute.setupPower GI.LogSquared.Affine.setupB + 269 + 1) n d

def principalWork (n d z work : ℕ) :=
  inspection n d + n^13 * (z + fee n d + work)

def principal (r : ℕ) (hs : M.action.Simple) (hp : 0 < M.dimension) :
    Linear M R c w u (principalWork n d z work) (n^13*calls) := by
  let Z := Central.Survey.run main r M hs hp
  let Y := last Z
  let B := chief T (Principal.child i Y) (Y.bounds hb) (src.child Y)
    h covers main polar z Z.series
  let A := TerminalEntry.fromSurvey T den i hb hc Z B hs
  apply VectorRoute.raise A
  · refine Nat.add_le_add (TerminalEntry.overhead_bound hb Z hdn) ?_
    exact (Nat.add_le_add_left (Nat.le_add_left work (z + fee n d)) _).trans
      (Principal.plus_one hb _)
  exact Principal.plus_one hb _

end GI.LogSquared.Wide.Top.RelativeLeaf
end
