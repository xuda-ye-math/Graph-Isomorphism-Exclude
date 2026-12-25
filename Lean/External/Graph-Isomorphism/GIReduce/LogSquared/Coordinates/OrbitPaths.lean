module

public import GITheory.LogSquared.Classical.Compare
public import GITheory.Bound.Layers.Lift

@[expose] public section

/-! # Search on the generating group and project the same ordered paths -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.FiniteAlgebra GI.LogSquared.Classical.Natural Module Submodule Sift

namespace TensorIndex

variable {E V G J : Type} [Field E] [AddCommGroup V] [Module E V] [Group G] [Group J]
    (Q : ProjectiveRight E J V) (π : G →* J) (s : List G) (x : V) (n : ℕ)
    [DecidableEq V] [DecidableEq (Submodule E V)]

def paths := stages (Q.subspaces.comap π) (E ∙ x) s n

theorem searched (forms : List (Dual E V)) (hf : Spans E forms) (hx : x ≠ 0) :
    (paths Q π s x n).map π = search Q forms x (s.map π) n := by
  rw [search_eq Q hf hx,paths,stages_map]
  rfl

theorem orderedOrbit (forms : List (Dual E V)) (hf : Spans E forms) (hx : x ≠ 0) :
    (paths Q π s x n).map (fun g => Q.act (π g) x) =
      readLines Q x (search Q forms x (s.map π) n) := by
  rw [← searched Q π s x n forms hf hx,readLines,List.map_map]
  rfl

end TensorIndex
end GI.LogSquared.Coordinates.Native
end
