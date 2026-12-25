module

public import GIReduce.LogSquared.Coordinates.PhysicalTable
public import GIReduce.Bound.Quartic.Inflation.Transport.Orbit

@[expose] public section

/-! # The ordered orbit search in physical row coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native


open GI.Tables GI.Faithful

namespace Ordered
variable {G : Type} [Group G] {m : ℕ} (T : GI.Tables.Input G) (e : Fin m ≃ Fin T.rows)
    (s : List G) (i j : Fin m)

def mover {m : ℕ} (a : RightAction G (Fin m)) (s : List G) (i j : Fin m) : Option G :=
  (Sift.orbitReps a i s).find? fun g => decide (a.act i g = j)

theorem tests : Sift.SameOrbitTests (action T e) T.action i (e i) s := by
  intro g _ h _
  exact e.symm.injective.eq_iff

theorem finds : mover (action T e) s i j = mover T.action s (e i) (e j) := by
  unfold mover
  rw [(tests T e s i).orbitReps_eq]
  apply List.find?_congr
  intro g _
  exact decide_eq_decide.mpr (Equiv.symm_apply_eq e)

end Ordered

end GI.LogSquared.Coordinates.Native
end
