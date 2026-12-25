module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Link

@[expose] public section

/-!
# One embedded request on the live path

The task issues requests without an auxiliary factor. The guard of the
embedding always opens, and its reply belongs to the embedded cover.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Tables.Fixed GI.Tables.Fixed.Quartic

open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame

namespace Link

variable (x : Link) (w : x.SmallAsk) (used : x.inner.reached w)

include used in
theorem guard : w.val.extra.degree = 0 :=
  x.inner.task.plain x.inner.f w used

abbrev lifted : x.Ask := Lift.ambient x.i w (x.guard w used)

theorem issue : x.resolve w =
    .charge (Lift.charge x.R x.T x.i w.val (Row.Enumeration.publicRates 0).operation)
      (.ask (x.lifted w used) fun z => .done (Lift.recover x.R x.T x.i w.val z)) := by
  unfold resolve Lift.Enumeration.resolve
  rw [dite_eq_left (x.guard w used)]

theorem active : x.reached (x.lifted w used) := by
  rw [reached,x.path_eq]
  refine List.mem_flatMap.mpr ⟨w,used,?_⟩
  rw [x.issue w used]
  exact List.mem_cons_self

theorem outgoing : x.inner.script w = x.script (x.lifted w used) := by
  change ((x.resolve w).requests x.f).flatMap x.script = _
  rw [x.issue w used]
  exact List.append_nil _

theorem incoming (h : x.sound) :
    x.inner.response w = x.response (x.lifted w used) := by
  change w.val.problem.response (addAuxiliary x.R w.val.extra) ((x.resolve w).run x.f) = _
  rw [x.issue w used]
  have good := h (x.lifted w used) (x.active w used)
  exact Rebase.response x.R x.T x.i w.val x.μ x.injective x.full x.same
    (x.f (x.lifted w used)) good

end Link

end GI.Quartic.TableRAM.Lifted
