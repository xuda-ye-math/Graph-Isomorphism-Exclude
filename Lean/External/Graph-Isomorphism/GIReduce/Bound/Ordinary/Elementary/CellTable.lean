module

public import GIReduce.Bound.Ordinary.Elementary.Cells
public import GIReduce.Bound.Ordinary.Elementary.Available

@[expose] public section

/-!
# A compatible nonprincipal table before passing to a quotient image

Every cell is computed on a label stabilizer and restored to the
ambient group. There are at most dimension squared such entries.
The table is compatible on that group and its solutions are exactly
the full affine answer.
-/

noncomputable section

namespace GI.Vector.Affine.Job.Seed

open GI.Faithful GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d a s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (h : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
    (hn : ¬ Principal N.action x.f)

def fullEntry (i j : w.Row) : w.Cell (w.index.symm i) (w.index.symm j) :=
  (w.service (w.index.symm i) h hs hn).cell (w.index.symm j)

def fullMatrix : Vector (Vector (Tables.Answer N.G) w.points.length) w.points.length :=
  Vector.ofFn fun i => Vector.ofFn fun j => (w.fullEntry h hs hn i j).answer

abbrev fullCell (i j : w.Row) := ((w.fullMatrix h hs hn).get i).get j

theorem fullCell_eq (i j : w.Row) :
    w.fullCell h hs hn i j = (w.fullEntry h hs hn i j).answer := by
  change (w.fullMatrix h hs hn)[i.val][j.val] = _
  rw [fullMatrix,Vector.getElem_ofFn,Vector.getElem_ofFn]

theorem fullCell_exact (i j : w.Row) :
    Tables.entries (w.fullCell h hs hn) i j =
      w.system.table x.target (w.index.symm i) (w.index.symm j) := by
  rw [Tables.entries,w.fullCell_eq]
  exact (w.fullEntry h hs hn i j).exact

theorem full_compatible : Compatible w.rowAction (Tables.entries (w.fullCell h hs hn)) := by
  constructor
  · intro i j g hg
    rw [w.fullCell_exact] at hg
    exact (congrArg w.index hg.1).trans (w.index.apply_symm_apply j)
  · intro i i' j j' g k l hg hk hl
    rw [w.fullCell_exact] at hg hk hl ⊢
    exact w.table_compatible.ternary hg hk hl

def fullTable : Tables.Input N.G where
  rows := w.points.length
  action := w.rowAction
  cell := w.fullCell h hs hn
  compatible := w.full_compatible h hs hn

theorem full_solutions : (w.fullTable h hs hn).solutions = x.solutions := by
  ext g
  rw [← w.table_exact hs]
  change (∀ i, g ∈ Tables.entries (w.fullCell h hs hn) i (w.rowAction.act i g)) ↔ _
  simp only [w.fullCell_exact,w.rowAction_eq]
  exact (w.index.symm.surjective.forall
    (p := fun j => g ∈ w.system.table x.target j (w.labels.act j g))).symm

theorem full_size (hz : N.Bounds s) : N.SmallTable s (w.fullTable h hs hn) := by
  refine ⟨(w.row_bound hs hn).trans hz.dimension,?_⟩
  intro i j z hz
  change w.fullCell h hs hn i j = some z at hz
  rw [w.fullCell_eq h hs hn i j] at hz
  exact (w.fullEntry h hs hn i j).short z hz

theorem full_exact {y : Tables.Answer N.G}
    (hy : (w.fullTable h hs hn).Good (Fintype.card P) y) :
    answers y = x.solutions ∧ ∀ b, y = some b → b.generators.length ≤ Nat.card P * Nat.card P := by
  refine ⟨hy.1.trans (w.full_solutions h hs hn),?_⟩
  rw [Nat.card_eq_fintype_card,← sq]
  exact hy.2

end GI.Vector.Affine.Job.Seed
