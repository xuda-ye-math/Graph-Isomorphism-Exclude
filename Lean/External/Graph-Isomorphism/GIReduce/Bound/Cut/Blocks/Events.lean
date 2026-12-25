module

public import GIReduce.Bound.Cut.Blocks.Construction

@[expose] public section

/-!
# Operation counts for the structural cut

The units are permutation operations, point images, table tests and
list comparisons. The orbit cost charges every comparison of the
unpruned candidates. Each join trial closes a relation on n² pairs
and scans the admissibility conditions before keeping the new table.
Both the old and the new relation are stored explicitly.

Kernel extraction uses a base on original points and computed blocks.
Its output supplies the input to generator compression. A membership
test for every position in that list is charged at the full union
degree and list-length bound.
-/

namespace GI.Faithful.CutWork

open GI.Service

def letters (l : ℕ) := 1 + 2*l

def orbit (n l : ℕ) := n * (n * letters l)^2

def pass (n l : ℕ) := n^2 * (4 + n + letters l) * (n^2 + 1)

def test (n : ℕ) := n^2 * (4 + 2*n) * (n^2 + 1)

def levels (n l : ℕ) :=
  Nat.clog 2 n * n^2 * (n^2 * pass n l + 2 * test n)

def raw (n l : ℕ) := l + (2*n)^2

def fuel (v : ℕ) := v^2 + 1

def candidates (v l : ℕ) := fuel v * (v * (v * (2 * (l + fuel v))))

def sift (v l : ℕ) :=
  (candidates v l + fuel v * v + 1) *
    (v * (orbit v (l + fuel v) + v * letters (l + fuel v)))

def kernel (n l : ℕ) := (raw n l + 1) * sift (2*n) (raw n l)

def units (n l : ℕ) :=
  n * orbit n l + levels n l + (2*n+1)^6 + kernel n l

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    {D : Domain G X} (P : Partition D) (s : List G)

omit [DecidableEq X] in
theorem class_count : Fintype.card (Quotient P.r) ≤ Fintype.card X :=
  Fintype.card_le_of_surjective _ Quotient.mk_surjective

theorem base_length :
    ((P.points.map (Sum.inr (α := X))) ++ D.points.map Sum.inl).length ≤ 2 * Fintype.card X := by
  rw [List.length_append,List.length_map,List.length_map,D.length,two_mul]
  exact Nat.add_le_add_right P.length_le _

theorem kernel_length :
    (D.ρ.kernelList P.action D.points P.points s).length ≤ raw (Fintype.card X) s.length := by
  have h := D.ρ.sum_base_of_faithful P.action D.points P.points D.covers D.faithful (listGroup s)
  refine (D.ρ.kernelList_length _ _ _ _ h).trans ?_
  rw [raw,D.length,pow_two,two_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right P.length_le _)
    (Nat.add_le_add_left (class_count P) _)) _

theorem rebuild_bound (ρ : RightAction G X) (b : List X) {v l : ℕ}
    (hd : Fintype.card X ≤ v) (hb : b.length ≤ v) (hl : s.length ≤ l) :
    Sift.rebuildCandidates ρ b (b.length * Fintype.card X + 1) s ≤ candidates v l := by
  have hf : b.length * Fintype.card X + 1 ≤ fuel v := by
    rw [fuel,pow_two]
    exact Nat.add_le_add_right (Nat.mul_le_mul hb hd) _
  exact (Sift.rebuildCandidates_le ρ _ _ _).trans (Nat.mul_le_mul hf (Nat.mul_le_mul hb
    (Nat.mul_le_mul hd (Nat.mul_le_mul_left _ (Nat.add_le_add hl hf)))))

theorem union_candidates :
    let b := P.points.map (Sum.inr (α := X)) ++ D.points.map Sum.inl
    Sift.rebuildCandidates (D.ρ.sum P.action) b
      (b.length * Fintype.card (X ⊕ Quotient P.r) + 1) s ≤
      candidates (2*Fintype.card X) (raw (Fintype.card X) s.length) := by
  intro b
  apply rebuild_bound s _ _ _ (base_length P) (Nat.le_add_right _ _)
  rw [Fintype.card_sum,two_mul]
  exact Nat.add_le_add_left (class_count P) _

end GI.Faithful.CutWork
