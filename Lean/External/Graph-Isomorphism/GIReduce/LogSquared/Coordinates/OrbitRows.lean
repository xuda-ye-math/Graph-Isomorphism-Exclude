module

public import GIReduce.LogSquared.Coordinates.OrbitPaths
public import GITheory.LogSquared.Classical.Dual
public import GITheory.LogSquared.Classical.FourthTarget

@[expose] public section

/-! # The ordered covector orbit is unchanged by renaming the generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module
open scoped _root_.Classical
namespace TensorIndex
variable {E V G J : Type} [Field E] [AddCommGroup V] [Module E V] [Group G] [Group J]
    (Q : ProjectiveRight E J V) (s : List J) (x : Dual E V) (n : ℕ)

def orbitRows := readLines (dualAction Q) x (lineReps (dualAction Q) x s n)

theorem fromSearch [DecidableEq (Dual E V)] (hx : x ≠ 0)
    (forms : List (Dual E (Dual E V))) (hf : Spans E forms) :
    readLines (dualAction Q) x (search (dualAction Q) forms x s n) = orbitRows Q s x n := by
  rw [search_eq _ hf hx]
  rfl

theorem originalOrder (π : G →* J) (l : List G) (e : l.map π = s) :
    orbitRows (Q.comap π) l x n = orbitRows Q s x n := by
  subst s
  change (paths (dualAction Q) π l x n).map (fun g => (dualAction Q).act (π g) x) =
    readLines (dualAction Q) x (Sift.stages (dualAction Q).subspaces
      (Submodule.span E {x}) (l.map π) n)
  rw [← Sift.stages_map,readLines,List.map_map]
  rfl

structure FromSeed (t : List (Fourth E (Dual E V))) : Prop where
  nonzero : x ≠ 0
  short : (orbitRows Q s x n).length ≤ n
  output : dualProducts (orbitRows Q s x n) = t

end TensorIndex
end GI.LogSquared.Coordinates.Native
end
