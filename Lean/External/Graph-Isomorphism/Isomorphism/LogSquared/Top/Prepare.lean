module

public import Isomorphism.LogSquared.Top.Matrix

@[expose] public section

/-!
# A refined coordinate table with scalar correction on the original vector
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top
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

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

structure Prepared (j : Internal d) (e : ℕ) (hg : GammaHat d N.G) (x : N.VectorPair) where
  input : Tables.Input N.G
  cost : ℕ
  bound : cost ≤ correctedBudget d N.action.weight (rowsBound j e) scalarCoefficient tracePower
  small : input.measure (N.available hg) ≤ capacity j e ^ 14
  finish : N.Raw → N.Raw
  correct : ∀ z, input.Good (Fintype.card P) z → x.Good (finish z)

variable (D : N.Chief) (covers : CoverFacts) (main : GI.CFSG) (polar : PolarFacts)
    (hg : GammaHat d N.G) (hb : N.Bounds n) (hn : n ≤ Cost.extent j e ^ 130)
    (ho : Chief.FromCover N n)

set_option maxHeartbeats 450000 in
def prepare (x : N.VectorPair) : Prepared j e hg x := by
  let _ := N.dimension_pos_iff.mp D.positive
  let _ := Fintype.ofFinite (Native.Whole D covers main (orbits D))
  have h : N.dimension ≤ rowsBound j e := hb.dimension.trans (within hn (by decide))
  have h₁ : slotProduct D ^ LocalBudget.exponent ≤ rowsBound j e ^ sourcePower :=
    slots D main ho ((Nat.le_self_pow (by decide : 6 ≠ 0) n).trans (within hn (by decide)))
  let L := PreSource.entries D covers main h₁ h scalarCoefficient tracePower traceCoefficient_pos
    (PreSource.suppliedRequests D covers main polar h h₁)
  have H := PreSource.scalar_table D covers main polar h h₁ x
  refine ⟨Physical.table D covers main x L,MatchTable.entryWork (joined D covers main) x L,
    H.1,size D covers main x L hg hb hn,GI.Vector.Affine.Frame.Coordinate.finish D.simple x,?_⟩
  intro z hz
  exact H.2 z ((Ordered.good (MatchTable.input (joined D covers main) x L)
    (Physical.order D covers main) _ z).mp hz)


end GI.LogSquared.Wide.Top
end
