module

public import Isomorphism.LogSquared.Top.Prepare
public import Isomorphism.LogSquared.RecoveryRAM.Descent
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Scalar.Finish

@[expose] public section

/-! # Every accepted prepared answer permits scalar correction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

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

variable (D : N.Chief) (covers : CoverFacts) (main : GI.CFSG) (polar : PolarFacts)
    (hg : GammaHat d N.G) (hb : N.Bounds n) (hn : n ≤ Cost.extent j e ^ 130)
    (ho : Chief.FromCover N n)


open GI.FiniteAlgebra.Transport

theorem projective (x : N.VectorPair) (a : N.Raw)
    (ha : (Top.prepare D covers main polar hg hb hn ho x).input.Good (Fintype.card P) a) :
    answers a ⊆ N.projectiveSet x.source x.target := by
  let _ := N.dimension_pos_iff.mp D.positive
  let _ := Fintype.ofFinite (Native.Whole D covers main (orbits D))
  have hd : N.dimension ≤ rowsBound j e := hb.dimension.trans (within hn (by decide))
  have hs : slotProduct D ^ LocalBudget.exponent ≤ rowsBound j e ^ sourcePower :=
    Top.slots D main ho ((Nat.le_self_pow (by decide : 6 ≠ 0) n).trans (within hn (by decide)))
  let L := PreSource.entries D covers main hs hd scalarCoefficient tracePower traceCoefficient_pos
    (PreSource.suppliedRequests D covers main polar hd hs)
  have eq := ha.1.trans (Physical.solutions D covers main x L)
  exact (eq.trans (MatchTable.solutions (joined D covers main) x L)).le.trans
    (MatchTable.projective (joined D covers main) x)

theorem finish_eq (x : N.VectorPair) (a : N.Raw) :
    (Top.prepare D covers main polar hg hb hn ho x).finish a =
      GI.Vector.Affine.Frame.Coordinate.finish D.simple x a := rfl

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
