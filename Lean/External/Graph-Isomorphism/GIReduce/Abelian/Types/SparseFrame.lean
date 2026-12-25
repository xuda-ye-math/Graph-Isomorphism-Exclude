module

public import GIReduce.Abelian.Types.SparseCorrect
public import GIReduce.Abelian.Types.Independent

@[expose] public section

/-!
# Sparse principal comparisons on the old permutation frame

The trace records only the pairs sent to the homogeneous service.
With at least two labels it leaves room for a denominator probe.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
variable [DecidableEq P] (A : Service N s hs hn) (x y : N.V)

abbrev Pair := Labels N s × Labels N s
abbrev Grid := Sparse.Grid N.G (Labels N s)

def anchor : Labels N s := (number N s hs hn).symm ⟨0,count_pos N s hs hn⟩

def comparisons : Query (Sparse.Reply N.G (I := Labels N s)) (Option (Grid N s)) := by
  let _ := labelEq N s
  exact Sparse.scan (roster N s hs hn) (anchor N s hs hn) N.G

def compareReply (ij : Pair N s) : Sparse.Reply N.G ij :=
  cell N s hs hn A x y ij.1 ij.2

def asked := (comparisons N s hs hn).requests (compareReply N s hs hn A x y)
def gathered := (comparisons N s hs hn).run (compareReply N s hs hn A x y)

def ValidComparisons : Prop :=
  ∀ z ∈ asked N s hs hn A x y, Correct N s hs hn A x y z.1 z.2

theorem asked_count :
    (asked N s hs hn A x y).length ≤
      (roster N s hs hn).length + ((roster N s hs hn).length-1)^2 := by
  let _ := labelEq N s
  exact Sparse.count _ _ _ (roster_full N s hs hn)

theorem asked_spare (hz : 2 ≤ (roster N s hs hn).length) :
    (asked N s hs hn A x y).length + 1 ≤ (roster N s hs hn).length ^ 2 := by
  let _ := labelEq N s
  exact Sparse.spare _ _ _ (roster_full N s hs hn) hz

theorem gathered_short {W : Grid N s} (hw : gathered N s hs hn A x y = some W)
    (i j : Labels N s) (z : GeneratorCoset N.G) (hz : W i j = some z) :
    z.generators.length ≤ Nat.card P * Nat.card P := by
  let _ := labelEq N s
  exact Sparse.scan_bound _ _ _ (distinct N s hs hn) (roster_full N s hs hn) _
    (fun _ _ _ he => cell_short N s hs hn A x y _ _ he) hw i j z hz

variable (h : ValidComparisons N s hs hn A x y)

include h in
theorem gathered_correct {Q : Type} [Group Q] (D : Projection (listGroup s) Q) :
    Sparse.Correct D.π (D.labels N.action) (table N.action (listGroup s) x y)
      (gathered N s hs hn A x y) := by
  let _ := labelEq N s
  exact Sparse.scan_exact _ _ _ (distinct N s hs hn) (roster_full N s hs hn) _ _
    (compatible N.action (listGroup s) x y).ternary
    (fun z hz => cell_exact N s hs hn A x y _ _ (h z hz))

include h in
theorem gathered_exact {W : Grid N s} (hw : gathered N s hs hn A x y = some W) :
    Projection.Recovery.Exact N.action W x y := by
  let _ := labelEq N s
  have he := Sparse.scan_exact _ (anchor N s hs hn) (compareReply N s hs hn A x y)
    (distinct N s hs hn) (roster_full N s hs hn) (MonoidHom.id N.G) (labelsAction N s)
    (compatible N.action (listGroup s) x y).ternary
    (fun z hz => cell_exact N s hs hn A x y _ _ (h z hz))
  change Sparse.Correct _ _ _ (gathered N s hs hn A x y) at he
  rw [hw] at he
  exact he

include h in
theorem gathered_failure (hw : gathered N s hs hn A x y = none) :
    {g | N.action.act g x = y} = ∅ := by
  let _ := labelEq N s
  have he := Sparse.scan_exact _ (anchor N s hs hn) (compareReply N s hs hn A x y)
    (distinct N s hs hn) (roster_full N s hs hn) (MonoidHom.id N.G) (labelsAction N s)
    (compatible N.action (listGroup s) x y).ternary
    (fun z hz => cell_exact N s hs hn A x y _ _ (h z hz))
  change Sparse.Correct _ _ _ (gathered N s hs hn A x y) at he
  rw [hw] at he
  rw [← table_matches N.action (listGroup s) x y]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  exact Set.notMem_empty _ ((show Matches (labelsAction N s)
    (fun i j => (MonoidHom.id N.G) '' table N.action (listGroup s) x y i j) = ∅
    from he).le (show g ∈ _ from fun i => ⟨g,hg i,rfl⟩))

end GI.Vector.Affine.Frame.Types
