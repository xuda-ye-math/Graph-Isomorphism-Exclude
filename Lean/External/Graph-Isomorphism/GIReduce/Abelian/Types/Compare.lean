module

public import GIReduce.Abelian.Types.Ticket

@[expose] public section

/-!
# Routing sparse comparisons to homogeneous vector questions

Each visited cell is asked exactly once. The issued comparison gives
the aligned vector pair rather than projecting the old kernel answer.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

variable [DecidableEq P] (x y : N.V) (f : Replies N s D C)

def comparison (z : Pair N s) : Ticket N s D C :=
  .compare z.1 (column z.1 x) (wanted z.1 (align N s hs hn z.1 z.2) y)

def oneCell (z : Pair N s) : Program N s D C (Sparse.Reply N.G z) :=
  .ask (comparison N s hs hn D C x y z) fun b =>
    let r := Dispatch.Result.shift (stabilizer z.1).subtype (align N s hs hn z.1 z.2) b
    .done ((Dispatch.Result.leaf (extra := 0) r rfl).shorten
      N.π N.points N.faithful N.full).answer

def collect : Program N s D C (Option (Grid N s)) :=
  (comparisons N s hs hn).substitute (oneCell N s hs hn D C x y)

theorem collect_run :
    (collect N s hs hn D C x y).run f =
      gathered N s hs hn (localService N s hs hn D C f) x y := by
  rw [collect,Query.run_substitute]
  rfl

theorem collect_trace :
    (collect N s hs hn D C x y).requests f =
      (asked N s hs hn (localService N s hs hn D C f) x y).map
        (comparison N s hs hn D C x y) := by
  rw [collect,Query.requests_substitute]
  change (asked N s hs hn (localService N s hs hn D C f) x y).flatMap
    (fun z => [comparison N s hs hn D C x y z]) = _
  induction asked N s hs hn (localService N s hs hn D C f) x y with
  | nil => rfl
  | cons z l ih => simp only [List.flatMap_cons,List.map_cons,ih,List.singleton_append]

theorem collect_valid (h : Valid N s hs hn D C f (collect N s hs hn D C x y)) :
    ValidComparisons N s hs hn (localService N s hs hn D C f) x y := by
  intro z hz
  apply correct_of_joint
  apply h (comparison N s hs hn D C x y z)
  rw [collect_trace]
  exact List.mem_map.mpr ⟨z,hz,rfl⟩

def Collected (o : Option (Grid N s)) : Prop :=
  match o with
  | none => {g | N.action.act g x = y} = ∅
  | some W => Projection.Recovery.Exact N.action W x y

theorem collect_exact (h : Valid N s hs hn D C f (collect N s hs hn D C x y)) :
    Collected N s x y ((collect N s hs hn D C x y).run f) := by
  have hc := collect_valid N s hs hn D C x y f h
  rw [collect_run]
  unfold Collected
  split
  next he => exact gathered_failure N s hs hn _ x y hc he
  next W he => exact gathered_exact N s hs hn _ x y hc he

end GI.Vector.Affine.Frame.Types
