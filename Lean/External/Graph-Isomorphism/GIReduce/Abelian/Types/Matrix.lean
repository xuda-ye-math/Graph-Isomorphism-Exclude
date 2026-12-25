module

public import GIReduce.Abelian.Types.Entry

@[expose] public section

/-!
# The principal comparison matrix

All ordered pairs are materialized once. The correctness theorem uses the
raw reply specification exactly on these pairs and recovers all original
group elements that carry the source vector to the target vector.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
variable [DecidableEq P] (A : Service N s hs hn) (x y : N.V)

def rowAction : RightAction N.G (Row N s hs hn) where
  act i g := number N s hs hn ((labelsAction N s).act ((number N s hs hn).symm i) g)
  act_one i := by rw [RightAction.act_one,Equiv.apply_symm_apply]
  act_mul i g h := by rw [RightAction.act_mul,Equiv.symm_apply_apply]

def matrix : Vector (Vector (Tables.Answer N.G) (roster N s hs hn).length)
    (roster N s hs hn).length :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    cell N s hs hn A x y ((number N s hs hn).symm i) ((number N s hs hn).symm j)

abbrev entry (i j : Row N s hs hn) := ((matrix N s hs hn A x y).get i).get j

theorem entry_eq (i j : Row N s hs hn) :
    entry N s hs hn A x y i j = cell N s hs hn A x y
      ((number N s hs hn).symm i) ((number N s hs hn).symm j) := by
  change (matrix N s hs hn A x y)[i.val][j.val] = _
  rw [matrix,Vector.getElem_ofFn,Vector.getElem_ofFn]

theorem entry_short (i j : Row N s hs hn) {u : GeneratorCoset N.G}
    (hu : entry N s hs hn A x y i j = some u) :
    u.generators.length ≤ Nat.card P * Nat.card P := by
  rw [entry_eq] at hu
  exact cell_short N s hs hn A x y _ _ hu

omit [DecidableEq P] in
theorem pair_count :
    Fintype.card (Row N s hs hn × Row N s hs hn) = Nat.card (Labels N s) ^ 2 := by
  rw [Fintype.card_prod,count N s hs hn,sq]
  exact congrArg₂ (· * ·) (Fintype.card_fin _) (Fintype.card_fin _)

omit [DecidableEq P] in
theorem pair_bound :
    Fintype.card (Row N s hs hn × Row N s hs hn) ≤ N.dimension ^ 2 := by
  rw [pair_count,count N s hs hn]
  exact Nat.pow_le_pow_left (count_le N s hs hn) _

variable (h : ∀ a b, Correct N s hs hn A x y a b)

include h in
theorem entry_exact (i j : Row N s hs hn) :
    Tables.entries (entry N s hs hn A x y) i j =
      table N.action (listGroup s) x y ((number N s hs hn).symm i)
        ((number N s hs hn).symm j) := by
  unfold Tables.entries
  rw [entry_eq]
  exact cell_exact N s hs hn A x y _ _ (h _ _)

include h in
theorem entry_compatible :
    Compatible (rowAction N s hs hn) (Tables.entries (entry N s hs hn A x y)) := by
  constructor
  · intro i j g hg
    rw [entry_exact N s hs hn A x y h] at hg
    exact (congrArg (number N s hs hn) hg.1).trans ((number N s hs hn).apply_symm_apply j)
  · intro i i' j j' g k l hg hk hl
    rw [entry_exact N s hs hn A x y h] at hg hk hl ⊢
    exact (compatible N.action (listGroup s) x y).ternary hg hk hl

def input : Tables.Input N.G where
  rows := (roster N s hs hn).length
  action := rowAction N s hs hn
  cell := entry N s hs hn A x y
  compatible := entry_compatible N s hs hn A x y h

theorem reindex {G I J : Type*} [Group G] (e : J ≃ I) (r : RightAction G I)
    (t : RightAction G J) (U : Table G I) (W : Table G J)
    (hUW : ∀ i g, U i (r.act i g) = W (e.symm i) (t.act (e.symm i) g)) :
    Matches r U = Matches t W := by
  ext g
  constructor
  · intro hg j
    obtain ⟨i,rfl⟩ := e.symm.surjective j
    exact (hUW i g).le (hg i)
  · intro hg i
    exact (hUW i g).ge (hg (e.symm i))

theorem solutions : (input N s hs hn A x y h).solutions = {g | N.action.act g x = y} := by
  rw [← table_matches N.action (listGroup s) x y]
  change Matches (rowAction N s hs hn) (Tables.entries (entry N s hs hn A x y)) = _
  refine reindex (number N s hs hn) _ _ _ _ (fun i g => ?_)
  rw [entry_exact N s hs hn A x y h,rowAction,Equiv.symm_apply_apply]

end GI.Vector.Affine.Frame.Types
