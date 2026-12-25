module

public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Reached
public import GIReduce.Vector.Homogeneous.Quartic.Projected.Table
public import GIReduce.Bound.LogSquared.VectorEntry.Recursive

@[expose] public section

/-!
# The visible top and full stabilizer images have the original root bounds
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.FullAttachment
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open GI.Abelian.Preliminary Track Focused
variable {d e w u n l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    (a : FullAttachment R e)
open GI.Faithful.Ordinary.Frame.Quartic.Script

instance ordered : AttachmentOrder a.labels :=
  AttachmentOrder.ofList (GI.Faithful.Ordinary.Frame.Quartic.Script.labels a.parent.problem a.system a.base)
    (labels_length _ _ _) (labels_full _ _ _) (labels_nodup _ _ _)

abbrev weights := Relative.blockWeights a.parent.prime a.parent.dim a.labels

theorem visible_eq : a.parent.problem.visibleState a.system a.base = a.profile :=
  a.parent.problem.visibleState_eq a.system a.base

theorem visible_reached : Track.Reaches R e (a.parent.problem.visibleState a.system a.base) :=
  a.visible_eq.symm ▸ a.reached

theorem admissible (i : a.labels) :
    GI.Abelian.Preliminary.Admissible (a.parent.problem.fullFactors a.system a.base i) (a.weights i) :=
  a.parent.problem.block_admissible a.system a.base i

theorem count_le : Fintype.card a.labels ≤ total a.weights :=
  a.parent.problem.block_count a.system a.base

theorem positive : 1 ≤ total a.weights :=
  a.parent.problem.block_nonempty a.system a.base

theorem local_bound (i : a.labels) :
    Nat.clog 2 (Nat.card (a.parent.problem.fullFactors a.system a.base i)) ≤ R.maxLog :=
  (bits_le _ i).trans a.reached.localOrder


variable (main : GI.CFSG)
include main

theorem domain_bound : a.parent.top + Fintype.card a.labels ≤ Cost.extent j e :=
  (Selected.extent main a.reached).2

theorem total_bound : total a.weights ≤ Cost.extent j e :=
  (Selected.extent main a.reached).1

theorem chart_bound : a.parent.top + Fintype.card a.labels +
    Fintype.card a.labels * a.parent.width + 2 ≤ Cost.extent j e := by
  have h := (by decide : 2 ≤ 16).trans j.min_measure
  exact ((Track.full_degree main a.reached).trans (Track.Child.power_bound e d j.measure h)).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) (by unfold Track.Child.sizePower; omega))

end GI.LogSquared.Wide.VectorEntry.FullAttachment
end
