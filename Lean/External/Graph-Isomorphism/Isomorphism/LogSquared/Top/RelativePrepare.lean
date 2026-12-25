module

public import Isomorphism.LogSquared.Top.RelativeMatrix

@[expose] public section

/-!
# Corrected cells retain complete fibers of the ambient quotient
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

open GI.LogSquared.Positions.Mixed.Chart
variable {L : Type} [Group L] (π : N.G →* L) (hk : π.ker ≤ N.action.left.ker)

structure Prepared (n : ℕ) (π : N.G →* L) (x : N.VectorPair) where
  input : Tables.Input N.G
  cost : ℕ
  bound : cost ≤ correctedBudget d N.action.weight (n^12) scalarCoefficient tracePower
  small : input.measure (Relative.presentation N) ≤ room n ^ 14
  visible : Visible π input
  finish : N.Raw → N.Raw
  correct : ∀ z, input.Good (Fintype.card P) z → x.Good (finish z)

variable (D : N.Chief) (covers : CoverFacts) (main : GI.CFSG) (polar : PolarFacts)
    (hb : N.Bounds n) (src : Sourced N.action n)

/-- The executable row order is the mixed-radix order of the coordinate
algorithm. Renumbering conjugates the action and leaves all fibers intact. -/
theorem visible_order {G H : Type} [Group G] [Group H] {m : ℕ}
    {μ : G →* H} {t : Tables.Input G} (f : Fin m ≃ Fin t.rows) (h : Visible μ t) :
    Visible μ (Ordered.input t f) := by
  refine ⟨?_,fun i j b hb => h.stable (f i) (f j) b hb⟩
  intro g hg
  have a := MonoidHom.mem_ker.mp (h.fixed hg)
  apply Equiv.Perm.ext
  intro i
  change f.symm (t.action.toPerm g (f i)) = i
  rw [a]
  exact f.symm_apply_apply i

set_option maxHeartbeats 720000 in
def prepare (x : N.VectorPair) : Prepared n π x := by
  let _ := N.dimension_pos_iff.mp D.positive
  let _ := Fintype.ofFinite (Native.Whole D covers main (orbits D))
  have h : N.dimension ≤ n^12 :=
    hb.dimension.trans (Nat.pow_le_pow_right (by have := hb.large; omega) (by decide : 6 ≤ 12))
  have h₁ := sourced_slots D main src (Nat.le_self_pow (by decide : 12 ≠ 0) _)
  let Y := PreSource.entries D covers main h₁ h scalarCoefficient tracePower traceCoefficient_pos
    (PreSource.suppliedRequests D covers main polar h h₁)
  have H := PreSource.scalar_table D covers main polar h h₁ x
  refine ⟨Physical.table D covers main x Y,MatchTable.entryWork (joined D covers main) x Y,
    H.1,size D covers main x Y hb,?_,GI.Vector.Affine.Frame.Coordinate.finish D.simple x,?_⟩
  · exact visible_order (t := MatchTable.input (joined D covers main) x Y)
      (Physical.order D covers main) (MatchTable.visible _ x Y π hk
        (fun _ hg => invisible D covers main hg))
  · intro z hz
    exact H.2 z ((Ordered.good (MatchTable.input (joined D covers main) x Y)
      (Physical.order D covers main) _ z).mp hz)

end GI.LogSquared.Wide.Top.RelativeLeaf
end
