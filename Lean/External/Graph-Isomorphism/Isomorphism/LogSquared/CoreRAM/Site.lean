module

public import Isomorphism.LogSquared.CoreRAM.Installed
public import Isomorphism.LogSquared.CoreRAM.Visits
public import GIReduce.Bound.LogSquared.VectorEntry.Entries

@[expose] public section

/-!
# The two entry points from a reached elementary layer
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.LogSquared.Wide
open GI.Quartic.Large.Linear.Jobs

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}


structure Site (R : Frame j) (e : ℕ) (A : Relative N u w v) : Prop where
  distinct : N.points.Nodup
  bounds : N.Bounds (VectorEntry.size j e)
  roots : A.roots.length ≤ (VectorEntry.size j e)^12
  path : Track.Reaches R e A.profile

namespace Site

open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype

variable {hd : 5 ≤ d} (L : Principal.Packet R e hd)
    (ho : L.item.task.Ordered) (a : L.item.task.Label L.frame)

include ho

theorem comparison (x y : GI.FiniteAlgebra.Solvable.part a)
    (h : Track.Reaches R e (show Principal.Question L.item L.live from (.compare a x y)).state) :
    Site R e (L.item.task.comparisonInput L.frame L.item.inside L.live L.exact a) := by
  refine ⟨L.item.distinct ho,L.item.task.comparison_bounds L.frame a L.extent,
    L.item.task.comparison_roots_bound L.frame L.item.inside L.live L.exact a L.extent,?_⟩
  rw [L.item.task.comparison_profile L.frame L.item.inside L.live L.exact a]
  exact h

theorem kernel (h : Track.Reaches R e (show Principal.Question L.item L.live from (.probe a)).state) :
    Site R e (L.item.task.kernelInput L.frame L.item.inside L.live a) := by
  refine ⟨L.item.distinct ho,L.item.task.kernel_bounds L.frame a L.extent,
    L.item.task.kernel_roots_bound L.frame L.item.inside L.live a L.extent,?_⟩
  rw [L.item.task.kernel_profile L.frame L.item.inside L.live a]
  exact h

end Site
end GI.LogSquared.CoreRAM
end
