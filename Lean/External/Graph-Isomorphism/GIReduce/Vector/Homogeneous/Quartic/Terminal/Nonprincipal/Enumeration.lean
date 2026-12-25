module

public import GIReduce.Bound.Ordinary.Elementary.Ledger
public import GITheory.Bound.Quartic.Scale
public import GITheory.Group.Semisimple.Exceptions

@[expose] public section

/-!
# A direct local orbit for the quartic time bound

An embedded group has at most d! elements and at most log₂(d!) generators.
The resulting automorphism bound fits the quartic local work allowance.
The entire stabilizer fiber can therefore be read before chart projection.
The long Schreier list stays local and is compressed inside each cell.
-/

namespace GI

theorem EmbedsSym.aut_work {G : Type*} [Group G] [Finite G] {d : ℕ} (h : EmbedsSym d G) :
    Nat.card (MulAut G) ≤ Quartic.workScale d := by
  have hG : Nat.card G ≤ 2^(d^2) := h.card.trans (Quartic.factorial_le_request d)
  refine (automorphism_count G).trans ?_
  rw [Quartic.workScale,show 4 = 2*2 from rfl,pow_mul d,pow_two (d^2),pow_mul]
  exact (Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (by positivity) h.order_log)

namespace Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Quartic GI.Tables.Bounded

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0} p P d} {x : Job M} (w : x.Seed)

structure OrbitRow (i : w.Index) where
  words : List (w.labels.stabilizer i)
  fits : words.length ≤ workScale d
  covers : Transversal (w.localAction i) 0 (w.localGens i) words

def directRow (hs : M.action.Simple) (hn : ¬ Principal M.action x.f) (i : w.Index) :
    w.OrbitRow i := by
  letI := w.componentEq i
  let R := representatives (w.localAction i) 0 (w.localGens i) (workScale d)
  have hr : R.isSome := by
    apply Option.isSome_iff_ne_none.mpr
    intro h
    exact (Orbit.overflow _ _ _ h).not_ge
      ((w.local_bound i hs hn).trans (w.embeds_image i).aut_work)
  have hv := representatives_valid (Option.some_get hr).symm
  exact ⟨R.get hr,hv.1,hv.2⟩

namespace OrbitRow

variable {w} {i : w.Index} (s : w.OrbitRow i) (j : w.Index)

def raw : Option (GeneratorCoset (w.labels.stabilizer i)) :=
  letI := w.componentEq i
  Orbit.read (w.localAction i) 0 (w.localGens i) s.words (w.aim i j)

theorem raw_exact : answers (s.raw j) = w.hits i j := by
  let := w.componentEq i
  exact Orbit.read_exact _ _ _ _ _ (w.localGens_eq i) s.covers

def cell : w.Cell i j := w.cell i j (s.raw j) (s.raw_exact j)

end OrbitRow
end Vector.Affine.Job.Seed
end GI

namespace GI.Vector.Homogeneous.Terminal.Nonprincipal

open GI.Faithful GI.Tables GI.Bound GI.Quartic
open GI.Vector.Affine.Job.Seed

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Affine.Frame.{0,0} p P d} {x : Affine.Job M}

def directPrice : Monomial := ⟨31,31⟩

structure Rows (w : x.Seed) where
  get : ∀ i : w.Index, w.OrbitRow i

namespace Rows

def build (w : x.Seed) (hs : M.action.Simple) (hn : ¬ Affine.Principal M.action x.f) :
    Rows w := ⟨w.directRow hs hn⟩

variable {w : x.Seed} (s : Rows w)

def matrix : Vector (Vector (Tables.Answer M.G) w.points.length) w.points.length :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    ((s.get (w.index.symm i)).cell (w.index.symm j)).answer

abbrev entry (i j : w.Row) := ((s.matrix.get i).get j)

theorem entry_eq (i j : w.Row) : s.entry i j =
    ((s.get (w.index.symm i)).cell (w.index.symm j)).answer := by
  change s.matrix[i.val][j.val] = _
  rw [matrix,Vector.getElem_ofFn,Vector.getElem_ofFn]

theorem entry_exact (i j : w.Row) :
    Tables.entries s.entry i j = w.system.table x.target (w.index.symm i) (w.index.symm j) := by
  rw [Tables.entries,s.entry_eq]
  exact ((s.get (w.index.symm i)).cell (w.index.symm j)).exact

def table : Tables.Input M.G where
  rows := w.points.length
  action := w.rowAction
  cell := s.entry
  compatible := by
    constructor
    · intro i j g hg
      rw [s.entry_exact] at hg
      exact (congrArg w.index hg.1).trans (w.index.apply_symm_apply j)
    · intro i i' j j' g k l hg hk hl
      rw [s.entry_exact] at hg hk hl ⊢
      exact w.table_compatible.ternary hg hk hl

theorem exact (hs : M.action.Simple) {y : Tables.Answer M.G}
    (hy : s.table.Good (Fintype.card P) y) : x.Good y := by
  refine ⟨hy.1.trans ?_,?_⟩
  · ext g
    rw [← w.table_exact hs]
    change (∀ i, g ∈ Tables.entries s.entry i (w.rowAction.act i g)) ↔ _
    simp only [s.entry_exact,w.rowAction_eq]
    exact (w.index.symm.surjective.forall
      (p := fun j => g ∈ w.system.table x.target j (w.labels.act j g))).symm
  · rw [Nat.card_eq_fintype_card,← sq]
    exact hy.2

/-- Traversal candidates, target probes, raw generators, one compression,
the local input list and the compressed output capacity. -/
def cellCost (i : w.Index) : ℕ :=
  letI := w.componentEq i
  let u := (s.get i).words.length
  let v := (w.localGens i).length
  let visits := Affine.Orbit.visits (w.localAction i) 0 (w.localGens i)
    (workScale d) (workScale d) [1]
  (visits + (u + u * (2*v))) + (1 + v + Fintype.card P^2)

def cost : ℕ := ∑ i : w.Row, w.points.length * s.cellCost (w.index.symm i)

theorem cell_priced (hz : M.Bounds n) (i : w.Index) :
    s.cellCost i ≤ (workScale d * n)^19 := by
  let := w.componentEq i
  have h₁ := (by decide : 1 ≤ 16).trans hz.large
  have hx : n ≤ workScale d * n := Nat.le_mul_of_pos_left _ (work_pos d)
  have h₂ := ((by decide : 2 ≤ 16).trans hz.large).trans hx
  have hone := Size.one (h₁.trans hx)
  have hc := Size.one (Nat.le_mul_of_pos_right (workScale d) h₁)
  have hw := Size.one ((s.get i).fits.trans (Nat.le_mul_of_pos_right (workScale d) h₁))
  have hp := Nat.pow_le_pow_left (hz.degree.trans (Nat.pow_le_pow_left hx 6)) 2
  rw [← pow_mul] at hp
  have hg := (w.localGens_length i).trans hp
  have ht := Size.mul (Size.one h₂) hg
  have hr := Affine.Orbit.visits_bound (w.localAction i) 0 (w.localGens i)
    (workScale d) (workScale d) [1] (Nat.succ_le_succ (Nat.zero_le _))
  have hv := hr.trans (Size.mul hc (Size.mul (Size.plus h₂ hc hone) (Size.plus h₂ hone ht)))
  exact Size.plus h₂ (Size.plus h₂ hv (Size.plus h₂ hw (Size.mul hw ht)))
    (Size.plus h₂ (Size.plus h₂ hone hg) hp)

theorem priced (hz : M.Bounds n) (hs : M.action.Simple)
    (hn : ¬ Affine.Principal M.action x.f) : s.cost ≤ directPrice.eval (workScale d) n := by
  change _ ≤ (workScale d)^31 * n^31
  rw [← Nat.mul_pow]
  have hx : n ≤ workScale d * n := Nat.le_mul_of_pos_left _ (work_pos d)
  have hw := (w.row_bound hs hn).trans (hz.dimension.trans (Nat.pow_le_pow_left hx _))
  apply le_trans _ (Size.mul hw (Size.mul hw (le_refl ((workScale d * n)^19))))
  have hc (i : w.Row) :=
    Nat.mul_le_mul_left w.points.length (s.cell_priced hz (w.index.symm i))
  simpa only [cost,Finset.sum_const,Finset.card_univ,Affine.Job.Seed.Row,Fintype.card_fin,
    smul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)

end Rows
end GI.Vector.Homogeneous.Terminal.Nonprincipal
