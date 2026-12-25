module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Sources

@[expose] public section

/-!
# Distinctness of the installed row orders

The principal chart uses the ordered isotypic labels. The orbit
chart uses the finite coordinate interval.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Abelian.Preliminary
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

theorem principal_nodup (L : First R t hd k) (b : L.Saved) (y : L.Chart) :
    (principalQuery L b y).C.rows.Nodup :=
  L.task.typeList_nodup L.frame

theorem orbit_nodup (z : Orbit.Job R t e hd k) : (orbitQuery z).C.rows.Nodup :=
  List.nodup_finRange _

end GI.Quartic.Large.Linear.Jobs.ChartRAM

