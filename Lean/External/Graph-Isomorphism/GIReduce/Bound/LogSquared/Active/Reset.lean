module

public import GIReduce.Bound.LogSquared.Active.Peak
public import GIReduce.Bound.LogSquared.Active.Chart

@[expose] public section

/-!
# Resetting the degree at a marked orbit chart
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

abbrev base := q.task.orbitBase F z
abbrev Mark := Affine.Marker z (z.orbitRep (q.task.gamma F) (base q z))

variable (r : Mark q z)

def degree := Affine.Marker.degree (q.task.gamma F) (base q z) r F.degree

def child : Mixed.State :=
  GI.Abelian.Preliminary.state (q.task.OrbitFamily F z) (q.task.orbitWeight F z)
    (q.task.top F).range (degree q z r) (degree q z r) F.degree

include he in
private theorem scale (hd : 5 ≤ d) :
    4 * d ^ ShortClass.degreePower ≤ Track.weight d e := by
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < d+2) he)
  rw [pow_add,Nat.mul_comm 4]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right d 2) _)
    (by rw [pow_one]; omega)

include hi hn hs he

theorem reset :
    degree q z r ≤ y.frame.degree + 2 * (Track.weight d e * y.frame.taskMass) := by
  have h₁ := q.task.dimension_interval F hi.1 hi.2
  have h₂ := hs.mass
  have := Nat.mul_le_mul_right y.frame.taskMass GI.CFSG.Scale.massGrowth_ge
  have h₃ : q.task.leaf.frame.dimension ≤ 4 * y.frame.taskMass := by omega
  have h₄ : q.task.leaf.frame.dimension * d ^ ShortClass.degreePower ≤
      Track.weight d e * y.frame.taskMass := by
    apply (Nat.mul_le_mul_right _ h₃).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (scale he hd)
  have h₅ := (Nat.le_mul_of_pos_right q.task.leaf.frame.dimension
    (pow_pos (by omega : 0 < d) ShortClass.degreePower)).trans h₄
  apply (Affine.Marker.degree_le (q.task.gamma F) (base q z) r q.task.leaf.simple hn
    (m := F.degree)).trans
  rw [two_mul]
  exact Nat.add_le_add hs.degree (Nat.add_le_add h₅ h₄)


end GI.LogSquared.Wide.Active
end
