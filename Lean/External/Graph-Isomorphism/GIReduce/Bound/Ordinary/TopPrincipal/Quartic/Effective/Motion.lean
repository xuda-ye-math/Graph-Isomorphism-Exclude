module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Intertwine
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Products

@[expose] public section

/-!
# Matrix test on the fourth power of a local action

Form all fourth-power entries from the original slot matrix. Tabulate
each entry once, then compare the two products on the full row set.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

open scoped Kronecker

variable {F R : Type} [Zero F] [DecidableEq R] (f : ∀ q : Op F, Reply q)
    (rs : List R) (T : Matrix R R F)

def fourRows (rs : List R) := (rs ×ˢ rs) ×ˢ (rs ×ˢ rs)

omit [DecidableEq R] in
theorem fourRows_length : (fourRows rs).length = rs.length ^ 4 := by
  simp only [fourRows,List.length_product,show 4 = 2 + 2 from rfl,pow_add,sq]

def tensorMatrix : Plan F (Matrix (Four R) (Four R) F) :=
  (Query.visit (fun z : Four R × Four R =>
    .ask (.mul (T z.1.1.1 z.2.1.1) (T z.1.1.2 z.2.1.2)) fun a =>
    .ask (.mul (T z.1.2.1 z.2.2.1) (T z.1.2.2 z.2.2.2)) fun b =>
    .ask (.mul a b) fun c => .done (z,c)) (fourRows rs ×ˢ fourRows rs)).bind fun m =>
    .done (Matrix.of fun i j => lookup (i,j) m)

theorem tensorMatrix_count : ((tensorMatrix rs T).requests f).length ≤ rs.length ^ 8 * 3 := by
  rw [tensorMatrix,Query.requests_bind,Query.requests,List.append_nil,
    show 8 = 4 * 2 from rfl,pow_mul,← fourRows_length,sq,← List.length_product]
  exact Query.visit_count _ _ _ (fun _ _ => Nat.le_refl _)

variable [One F] [Neg F] (A B : Matrix (Four R) (Four R) F)

def moves : Plan F Bool :=
  (tensorMatrix rs T).bind fun m => intertwine (fourRows rs) A B m

theorem moves_count :
    ((moves rs T A B).requests f).length ≤ rs.length ^ 8 * (4 * rs.length ^ 4 + 6) := by
  rw [moves,Query.requests_bind,List.length_append]
  refine Nat.le_trans (Nat.add_le_add (tensorMatrix_count f _ _) (intertwine_count f _ _ _ _)) ?_
  rw [fourRows_length]
  exact le_of_eq (by ring)

end GI.Vector.Coordinates.Decompose.Effective

namespace GI.Vector.Coordinates.Decompose.Effective

open scoped Kronecker

variable {F R : Type} [Field F] [DecidableEq F] [DecidableEq R] [Fintype R]
    {rs : List R} (hr : Listing rs) (T : Matrix R R F) (A B : Matrix (Four R) (Four R) F)

include hr in
theorem tensorMatrix_run :
    (tensorMatrix rs T).run arithmetic = (T ⊗ₖ T) ⊗ₖ (T ⊗ₖ T) := by
  rw [tensorMatrix,Query.run_bind,Query.visit_run]
  simp only [Query.run,arithmetic]
  ext i j
  exact lookup_load _ (fun z : Four R × Four R =>
    ((T ⊗ₖ T) ⊗ₖ (T ⊗ₖ T)) z.1 z.2) (i,j) (hr.prod.prod.prod.full _)

include hr in
theorem moves_run :
    (moves rs T A B).run arithmetic = true ↔
      ((T ⊗ₖ T) ⊗ₖ (T ⊗ₖ T)) * A = B * ((T ⊗ₖ T) ⊗ₖ (T ⊗ₖ T)) := by
  rw [moves,Query.run_bind,tensorMatrix_run hr,intertwine_run (rs := fourRows rs) hr.prod.prod]

end GI.Vector.Coordinates.Decompose.Effective
