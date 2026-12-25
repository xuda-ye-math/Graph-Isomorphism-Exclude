module

public import GIReduce.Auxiliary.Projection.Basis
public import GITheory.Auxiliary.Projection.Stable

@[expose] public section

/-!
# Stored data for a projection step

There are two spanning lists and two lists of lifts. The length
of the latter is fixed by the original permutation generators.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

variable [Finite (RowEnd F V)] {n : ℕ} {l : List G} {r : List H}
  {S : Stage A.operators B.operators x}

namespace Side

structure Record (A : Side F G V) (U : Submodule F V) (l : List G) (n : ℕ) where
  rows : List V
  span : rowSpan F rows = U
  bound : rows.length ≤ n*n
  lifts : A.Lifts U
  labels : lifts.pairs.map A.label = l

def start (A : Side F G V) (b : Basis (Fin n) F V) (l : List G) (hl : listGroup l = ⊤) :
    A.Record ⊤ l n := by
  let ps : List A.Pair := l.map fun g => (g,1)
  have he : ps.map A.label = l := by
    rw [List.map_map]
    exact List.map_id _
  refine ⟨_,rowSpan_basis b,?_,⟨ps,?_,by rw [he,hl]⟩,he⟩
  · rw [List.length_map,List.length_finRange]
    exact Nat.le_mul_self _
  · exact fun _ _ _ _ => Submodule.mem_top

namespace Record

variable {U : Submodule F V} (R : A.Record U l n)
  [DecidableEq F] (b : Basis (Fin n) F V) {m : ℕ} (a : Basis (Fin m) F A.coeff)

def algebra := R.lifts.basis a b R.rows R.span

theorem size : (R.algebra b a).1 ≤ n*n :=
  R.lifts.length a b R.rows R.span

theorem initial_size : (R.lifts.startRows a b R.rows).length = m+l.length := by
  rw [R.lifts.start_length]
  exact congrArg (m + ·) ((List.length_map _).symm.trans (congrArg List.length R.labels))

end Record
end Side

namespace Stage

structure Records (S : Stage A.operators B.operators x) (l : List G) (r : List H) (n : ℕ) where
  left : A.Record S.U l n
  right : B.Record S.W r n

def Passes.record (h : S.Passes y l) {t : ℕ} (b : Basis (Fin t) F S.E) (hb : t ≤ n*n) :
    A.Record S.newU l n :=
  ⟨cyclicRows b x,Side.rows_space b x,by rw [cyclicRows_length]; exact hb,h.lifts,h.ordered⟩

end Stage

end GI.Auxiliary.Projection
