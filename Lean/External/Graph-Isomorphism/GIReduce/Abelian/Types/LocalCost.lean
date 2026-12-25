module

public import GIReduce.Abelian.Types.Principal

@[expose] public section

/-!
# A single outer charge for principal orchestration

The principal query tree contains no internal charge constructors.
The explicit fee is attached once when the actual elementary task
substitutes the recursive and top calls.
-/

namespace GI.Abelian.Types.Sparse

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch

variable {G I : Type*} [Group G]

variable [DecidableEq I] (l : List I) (a : I)

variable (A : ∀ t : I × I, Reply G t)

omit [Group G] in
theorem batch_local (es : List (I × I)) :
    (batch G es).localCost A = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [batch,Query.localCost,Query.localCost_bind,ih,Query.localCost]

theorem scan_local : (scan l a G).localCost A = 0 := by
  rw [scan,Query.localCost_bind,batch_local]
  split
  · rfl
  · rw [Query.localCost_bind,batch_local,Query.localCost]

end GI.Abelian.Types.Sparse

namespace GI.Abelian.Types.ChartAnswer

open GI.Abelian.Preliminary GI.Service

variable {D U Q X : Type*} [Group D] [Group U] [Group Q] {m n : ℕ}
    [Fintype X] [DecidableEq X]
    (π : U →* Q) (φ : U →* Equiv.Perm (Fin n)) (hk : φ.ker ≤ π.ker)
    (w : List U) (hw : listGroup w = ⊤)
    (u : Q →* Equiv.Perm (Fin m)) (hu : Function.Injective u)
    (f : D →* U) (s : List D) (r : List U) (L : Domain D X)
    (v : Option (GeneratorCoset φ.range)) (A : ∀ a : Request φ.range, a.Reply)

theorem issue_local :
    (issue π φ hk w hw u hu f s r L v).localCost A = 0 := by
  cases v with
  | none => rfl
  | some z => rw [issue,Query.localCost_bind]; rfl

end GI.Abelian.Types.ChartAnswer

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

variable [DecidableEq P] {m : ℕ} (R : Numbered d m Q)
    (x y : N.V) (f : Replies N s D C) (W : Grid N s)

theorem collect_local : (collect N s hs hn D C x y).localCost f = 0 := by
  let _ := labelEq N s
  rw [collect,Query.localCost_substitute]
  have ht (i : Pair N s) : (oneCell N s hs hn D C x y i).localCost f = 0 := rfl
  simp only [comparisons,Sparse.scan_local,ht,List.map_const',List.sum_replicate,
    smul_zero,zero_add]

theorem submit_local (t : Tables.Answer Q) (b : Tables.Answer (listGroup s)) :
    (finalStage N s hs hn D C R W t b).localCost f = 0 := by
  rw [finalStage,Query.reindex_cost]
  simp only [submit,Projection.Recovery.issue,ChartAnswer.issue_local]

theorem grid_local (o : Option (Grid N s)) :
    (finishGrid N s hs hn D C R o).localCost f = 0 := by
  cases o with
  | none => rfl
  | some M =>
    simp only [finishGrid,after]
    split
    · split
      · rfl
      · rw [Query.localCost,Query.localCost,submit_local]
    · rfl

theorem principal_local : (principal N s hs hn D C R x y).localCost f = 0 := by
  rw [principal,Query.localCost_bind,execute,Query.localCost_bind,collect_local,
    grid_local,Query.localCost]

end GI.Vector.Affine.Frame.Types
