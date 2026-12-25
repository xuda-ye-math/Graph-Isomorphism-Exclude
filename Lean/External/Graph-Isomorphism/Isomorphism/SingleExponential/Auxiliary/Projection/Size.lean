module

public import Isomorphism.SingleExponential.Auxiliary.Projection.Step

@[expose] public section

/-!
# Size of the projection record

Each operator takes one row of width the square of the dimension.
Every correction list stays in the original order, and each
spanning list has at most that same square many entries.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected
open Formula First First.Image GI.RAM.Quartic BasisRAM

namespace Board

variable (q : Board)

def cell := q.n*q.n + 1 + q.n*q.n*q.p
def height := q.n*q.n + (q.l.length + q.r.length)
def cap := Elimination.capacity q.p q.height (q.n*q.n)
def room := 5*q.cell + 18*q.cap + 14

private theorem joined (a b : Bits) :
    (Double.join a b).length = 2*a.length + 1 + b.length := by
  rw [Double.join,First.Quartic.Inflation.Affine.Mixed.Replay.wrap,List.length_append,List.length_append,Codec.nat_length]
  omega

variable {d : ℕ} {V : Type} [AddCommGroup V] [Module q.F V] (b : Basis (Fin d) q.F V)
    (hd : d ≤ q.n*q.n)
include hd

private theorem row_size (v : V) : (vector b v).length ≤ q.cell := by
  have h := Coeff.vector_length (axes b).tests (fun f => f v)
  simp only [axes,Coordinates.fromBasis,List.length_map,List.length_finRange] at h
  exact h.trans (Nat.add_le_add (Nat.add_le_add_right hd _) (Nat.mul_le_mul_right _ hd))

private theorem matrix_size (l : List V) (hl : l.length ≤ q.height) :
    (matrix b l).length ≤ q.cap := by
  have h := Elimination.rows_length (axes b).tests l
  have he : (axes b).tests.length = d := by
    simp only [axes,Coordinates.fromBasis,List.length_map,List.length_finRange]
  rw [he] at h
  exact h.trans (Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul hl
    (Nat.add_le_add (Nat.add_le_add_right hd _) (Nat.mul_le_mul_right _ hd))))

omit hd

private theorem count : q.n*q.n ≤ q.height := Nat.le_add_right _ _

theorem saved_size {U : Submodule q.F q.V} (t : q.A.Record U q.l q.n) :
    (q.saved t).length ≤ 3*q.cap + 1 := by
  have h := q.matrix_size q.b (Nat.le_mul_self _) t.rows (t.bound.trans q.count)
  have le : t.lifts.matrices.length ≤ q.height := by
    rw [Side.Lifts.matrices,List.length_map,← List.length_map (f := q.A.label),t.labels]
    exact (Nat.le_add_right _ q.r.length).trans (Nat.le_add_left _ _)
  have k := q.matrix_size (rowEndBasis q.b) le_rfl _ le
  rw [saved,joined]
  change (q.rows t.rows).length ≤ _ at h
  change (q.mats t.lifts.matrices).length ≤ _ at k
  omega

theorem snapshot_size (R : q.Current) :
    (q.snapshot R).length ≤ 2*q.cell + 9*q.cap + 5 := by
  have h : (q.vec R.target).length ≤ q.cell := q.row_size q.b (Nat.le_mul_self _) _
  have l := q.saved_size R.records.left
  have r := q.flip.saved_size R.records.right
  rw [show q.flip.cap = q.cap by
    change Elimination.capacity q.p (q.n*q.n + (q.r.length + q.l.length)) _ = _
    rw [Nat.add_comm q.r.length]; rfl] at r
  rw [snapshot,joined,joined]
  omega

theorem question_size (y : q.V) {D : Subalgebra q.F q.M} (e : IndexedBasis q.F D)
    (he : e.1 ≤ q.n*q.n) : (q.question y e).length ≤ 2*q.cell + q.cap + 1 := by
  have h : (q.vec y).length ≤ q.cell := q.row_size q.b (Nat.le_mul_self _) _
  have l : (columns e.2 (rowEndBasis q.b) D.val).length ≤ q.cap :=
    q.matrix_size (rowEndBasis q.b) le_rfl _ (by
      simpa only [axes,Coordinates.fromBasis,List.length_map,List.length_finRange] using
        he.trans q.count)
  rw [question,joined]
  omega

theorem wire_size (z : q.Place) : (q.wire z).length ≤ q.room := by
  unfold room
  cases z with
  | inl R =>
    have h := q.snapshot_size R
    rw [wire,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega
  | inr t =>
    cases t with
    | empty => simp [wire,result]
    | left u =>
      have h := q.question_size u.target u.basis u.bound
      simp only [wire,result,List.length_append,List.length_cons,List.length_nil]
      omega
    | right u =>
      have h := q.question_size u.target u.basis u.bound
      simp only [wire,result,List.length_append,List.length_cons,List.length_nil]
      omega
    | common u =>
      have h := q.snapshot_size u.toState
      have k : (q.op u.value.val.val).length ≤ q.cell :=
        q.row_size (rowEndBasis q.b) le_rfl _
      simp only [wire,result,List.length_append,List.length_cons,List.length_nil,joined]
      omega

end Board

theorem Visible.capacity {α : Type} {Γ : Formula.Context α} {q : α → Board}
    (h : Visible Γ q) : Num Γ (fun i => (q i).room) := by
  have n := h.space.endBasis.size
  have c := (n.add (Num.const _ 1)).add (n.mul h.space.prime)
  have m := n.add (h.count.add h.flip.count)
  have k := Elimination.capacity_num h.space.prime m n
  exact (((Num.const _ 5).mul c).add ((Num.const _ 18).mul k)).add (Num.const _ 14)

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
