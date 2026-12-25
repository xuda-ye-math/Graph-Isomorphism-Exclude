module

public import Isomorphism.LogSquared.CoreRAM.Layers
public import GIReduce.Bound.LogSquared.Wide.Pieces

@[expose] public section

/-!
# Point order for the tasks the ordinary dialogue actually visits
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Linked
variable {B : Branch.{i,k,0}} {x : B.Node}
    (go : B.Calls (reply (F := F) (c := c) (w := w) (u := u)) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

open scoped IsMulCommutative GI.Faithful.Layer.Slice
namespace Pieces
variable {v : Internal d} {R : Frame v} {ht : R.Exact} {hd : 5 ≤ d}

variable {go} (fee : ℕ) (D : ∀ q : R.RawRemaining ht hd, Leg go work calls q)
    (f : Inputs F c w u)


theorem ordered (q : R.RawRemaining ht hd) (hq : q ∈ asked fee D f) : q.Ordered :=
  R.rawLayers_ordered ht hd fee (supplied D f) q hq

theorem direct_distinct (q : Affine.Raw.Item R hd)
    (h : .direct (.affine q) ∈ asked fee D f) : q.task.leaf.frame.points.Nodup :=
  q.distinct (ordered fee D f _ h)

theorem copy_distinct (z : GeneratorCoset R.Fiber) (q : Affine.Raw.Item (R.originalFrame z) hd)
    (h : .double z (.affine q) ∈ asked fee D f) : q.task.leaf.frame.points.Nodup :=
  q.distinct (ordered fee D f _ h)

end Pieces
end GI.LogSquared.Wide
end
