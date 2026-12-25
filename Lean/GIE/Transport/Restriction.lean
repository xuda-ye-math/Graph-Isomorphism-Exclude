module

public import GIE.Transport.Levels

@[expose] public section

/-!
# A fourth-power comparison in a common small chart

The source supplies the selected names. Having the same previous moment
forces both candidates to factor through the same reconstruction matrix.
Only the names and their evaluations are needed by the algorithm.
-/

namespace GIE.Transport

open Matrix

variable {K n m k r u : Type*} [Field K]
  [Fintype n] [Fintype m] [Fintype k] [Fintype r] [Fintype u]

omit [Fintype m] [Fintype k] in
theorem select_columns [DecidableEq n] (A : Matrix m n K) (e : k → n) :
    A * (1 : Matrix n n K).submatrix id e = columns A e := by
  simpa only [columns, Matrix.mul_one, Matrix.submatrix_id_id] using
    (Matrix.submatrix_mul A (1 : Matrix n n K) id id e Function.bijective_id).symm

theorem compare_selected [DecidableEq n] {A : Matrix m n K}
    {X : Matrix r n K} {Y : Matrix u n K}
    (e : k → n) (span : SameColumns A (columns A e))
    (hx : GramSafe X) (hy : GramSafe Y) (ex : Xᵀ*X = Aᵀ*A) (ey : Yᵀ*Y = Aᵀ*A) :
    fourth (columns X e) = fourth (columns Y e) ↔ fourth X = fourth Y := by
  let P := (1 : Matrix n n K).submatrix id e
  obtain ⟨D,hD⟩ := span.1
  have h : A * P * D = A := by rw [show A * P = columns A e from select_columns _ _,hD]
  have lift := hx.translate ex P D h
  rw [← select_columns, ← select_columns]
  exact compressed_fourth hy (ey.trans ex.symm) P D lift

variable {I J : Type*} [DecidableEq I] {s : ℕ} {f : J → Finset I}

theorem previous (h : Level f s) (A B : Family I) :
    (rows K A f)ᵀ * rows K A f = (rows K B f)ᵀ * rows K B f ↔
      Agree K A B (2*s) := (gram_iff _ _ _ _).trans (h.square.test K A B)

theorem following (h : Level f s) (A B : Family I) :
    fourth (rows K A f) = fourth (rows K B f) ↔ Agree K A B (2*(2*s)) :=
  (fourth_iff A B f).trans (h.square.square.test K A B)

theorem advance {A X Y : Family I} {l : List I} {i : ℕ} (hl : ∀ x, x ∈ l)
    (hx : passes K X l i) (hy : passes K Y l i)
    (ex : Agree K X A (2*2^i)) (ey : Agree K Y A (2*2^i)) :
    fourth (evaluate K X (compact K A l i)) = fourth (evaluate K Y (compact K A l i)) ↔
      Agree K X Y (2*(2*2^i)) := by
  let a := names l i
  let c := compact K A l i
  let e : Fin c.length → Fin a.length := fun j =>
    (List.mem_iff_get.mp (compact_subset K A l i (c.get_mem j))).choose
  have same (B : Family I) : columns (evaluate K B a) e = evaluate K B c := by
    ext x j
    change indicator K (a.get (e j)) x.val = indicator K (c.get j) x.val
    exact congrArg (fun s => indicator K s x.val)
      (List.mem_iff_get.mp (compact_subset K A l i (c.get_mem j))).choose_spec
  have h := level_names l hl i
  have eq := compare_selected e (A := evaluate K A a) (X := evaluate K X a)
    (Y := evaluate K Y a) (by rw [same]; exact compact_spans _ _ _ _)
    ((compact_test K X l i).mpr hx) ((compact_test K Y l i).mpr hy)
    ((previous h X A).mpr ex) ((previous h Y A).mpr ey)
  rw [same X, same Y] at eq
  exact eq.trans (following h X Y)

end GIE.Transport
