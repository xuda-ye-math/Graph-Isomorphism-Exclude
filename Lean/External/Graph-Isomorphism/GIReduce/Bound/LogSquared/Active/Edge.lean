module

public import GIReduce.Bound.LogSquared.Active.Reset

@[expose] public section

/-!
# The actual preliminary node on a nonprincipal path
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

open GI.Abelian.Preliminary GI.Vector.Affine
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
variable (hs : Mixed.Source y.frame F) (he : ShortClass.degreePower + 1 ≤ e)

variable (r : Mark q z) (ht : F.Exact)
include hi hn hs he

theorem growth : Mixed.Growth (Track.weight d e) (ordinary y.frame) (child q z r) := by
  refine Mixed.Growth.reset (x := ordinary y.frame) (y := child q z r)
    (A := Track.weight d e) ?_ hs.degree le_rfl (reset q hi z hn hs he r)
  have hm := q.task.orbitMass_interval F z hi.1 hi.2 hn
  have h₂ := hs.mass
  have := Nat.mul_le_mul_right y.frame.taskMass GI.CFSG.Scale.massGrowth_ge
  change q.task.orbitMass F z ≤ GI.CFSG.Scale.massGrowth * y.frame.taskMass
  omega

include main ha ht in
theorem edge : Mixed.Edge d (Track.weight d e) (ordinary y.frame) (child q z r) := by
  refine Mixed.Edge.expansion (x := ordinary y.frame) (y := child q z r)
    (orbitStep q ha hi main z hn hs) (by intro h; cases h) ?_ ?_ ?_
  · change localBits (q.task.OrbitFamily F z) ≤ y.frame.maxLog
    apply le_trans _ hs.order
    unfold localBits
    apply Finset.sup_le
    exact fun O _ => q.task.orbit_log F z hn ha O q.inside
  · exact (q.task.top_size F ht).trans hs.top
  exact growth q hi z hn hs he r

include main ha ht in
theorem reached : Track.Reaches R e (child q z r) :=
  .extend y.reached (edge q ha hi main z hn hs he r ht)


end GI.LogSquared.Wide.Active
end
