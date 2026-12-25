module

public import GIReduce.LogSquared.Coordinates.Cells

@[expose] public section

/-!
# The refined table as a matching input on the original faithful cover
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine.Frame GI.FiniteAlgebra.Transport
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

namespace MatchTable

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F)) (x : N.VectorPair)

variable [DecidableEq P] {b : ℕ} (L : Local A b)

def matrix (i j : Fin (Fintype.card A.I)) := (solve A x i j L).reply.data

theorem matrix_exact : Tables.entries (matrix A x L) = table A x :=
  funext fun i => funext fun j => (solve A x i j L).exact

def input : Tables.Input N.G where
  rows := Fintype.card A.I
  action := A.numbered.labels
  cell := matrix A x L
  compatible := by rw [matrix_exact]; exact table_compatible A x

theorem short (i j : Fin (input A x L).rows) (z : GeneratorCoset N.G)
    (h : (input A x L).cell i j = some z) :
    z.generators.length ≤ Nat.card P * Nat.card P :=
  (solve A x i j L).reply.short _ h

theorem solutions :
    (input A x L).solutions = Matches A.numbered.labels (table A x) := by
  change Matches A.numbered.labels (Tables.entries (matrix A x L)) = _
  rw [matrix_exact]

theorem correct (hs : N.action.Simple) (a : N.Raw)
    (ha : (input A x L).Good (Fintype.card P) a) :
    x.Good (Coordinate.finish hs x a) := by
  have he := ha.1.trans (solutions A x L)
  exact Coordinate.finish_good hs x a ((includes A x).trans he.ge)
    (he.le.trans (projective A x)) ha.2

def entryWork := ∑ i, ∑ j, (solve A x i j L).work

theorem work (m c : ℕ) (hk : Fintype.card A.I ≤ m ^ c) :
    entryWork A x L ≤ m ^ (c*2) * b := by
  apply le_trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => (solve A x i j L).bound)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← mul_assoc,← sq,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)

end MatchTable
end

end GI.LogSquared.Coordinates

