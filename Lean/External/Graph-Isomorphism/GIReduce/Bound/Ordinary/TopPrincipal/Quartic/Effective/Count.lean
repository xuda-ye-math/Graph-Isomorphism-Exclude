module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Program

@[expose] public section

/-!
# Field operation counts for the matrix-unit routine

These bounds apply to the actual recorded requests for any reply
function. Matrix entry lookups and list traversal are separate.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

variable {F X R : Type} {I : X → Type} [Zero F] (f : ∀ q : Op F, Reply q)

theorem dot_count (v : R → F) (l : Entries R F) :
    ((dot v l).requests f).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons u t ih =>
    rcases u with ⟨i,x⟩
    simp only [dot,Query.requests,Query.requests_bind,List.length_cons,List.length_append,
      List.length_nil,ih,Nat.mul_succ]

theorem step_count (rows : List R) (M : R → R → F) (v : Entries R F) :
    ((step rows M v).requests f).length ≤ rows.length * (2 * v.length) := by
  refine Query.visit_count _ _ _ (fun i _ => ?_)
  simp only [Query.requests_bind,Query.requests,List.append_nil,dot_count,Nat.le_refl]

namespace Input

variable (D : Input F X R I) (j k : ∀ i, I i) (v : R → F)

theorem apply_length (xs : List X) :
    ((D.applySlots j k v xs).run f).length = D.rows.length := by
  cases xs <;> simp only [applySlots,load,Query.run_bind,Query.run,step,Query.visit_run,
    List.length_map]

theorem apply_count (xs : List X) :
    ((D.applySlots j k v xs).requests f).length ≤
      xs.length * (D.rows.length * (2 * D.rows.length)) := by
  induction xs with
  | nil => simp only [applySlots,Query.requests,List.length_nil,Nat.le_refl,Nat.zero_mul]
  | cons i xs ih =>
    rw [applySlots,Query.requests_bind,List.length_append,List.length_cons,Nat.succ_mul]
    apply Nat.add_le_add ih
    refine Nat.le_trans (step_count f _ _ _) ?_
    rw [apply_length]
    exact Nat.le_refl _

def cost := D.slots.length * (D.rows.length * (2 * D.rows.length))

variable [DecidableEq R] [One F]

theorem scan_count (pairs : List (R × R)) :
    ((D.scan pairs).requests f).length ≤ pairs.length * (D.cost + 1) := by
  induction pairs with
  | nil => simp only [scan,Query.requests,List.length_nil,Nat.zero_mul,Nat.le_refl]
  | cons pair pairs ih =>
    rcases pair with ⟨r,c⟩
    rw [scan,Query.requests_bind,List.length_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm (_ * _),Nat.add_assoc D.cost]
    refine Nat.add_le_add (D.apply_count f _ _ _ _) ?_
    rw [Query.requests,List.length_cons,Nat.add_comm 1]
    apply Nat.add_le_add_right
    cases f (.nonzero _) with
    | true => exact Nat.zero_le _
    | false => exact ih

theorem locate_count :
    (D.locate.requests f).length ≤ D.rows.length ^ 2 * (D.cost + 1) := by
  simpa only [locate,List.length_product,sq] using D.scan_count f (D.rows ×ˢ D.rows)

variable (z : Pivot R F)

omit [One F] in
theorem read_count :
    ((D.read z v).requests f).length ≤ D.columns.length * (D.cost + 1) := by
  apply Query.visit_count
  intro i _
  simp only [Query.requests_bind,coefficient,Query.requests,List.append_nil,List.length_append,
    List.length_cons,List.length_nil]
  exact Nat.add_le_add_right (D.apply_count f _ _ _ _) _

theorem component_count (u : (∀ i, I i) → F) (r : R) :
    ((D.component z u r).requests f).length ≤ D.columns.length * D.cost + 2 * D.columns.length := by
  rw [component,Query.requests_bind,List.length_append,dot_count,Query.visit_run,List.length_map]
  apply Nat.add_le_add_right
  apply Query.visit_count
  intro j _
  simp only [Query.requests_bind,Query.requests,List.append_nil]
  exact D.apply_count f _ _ _ _

theorem write_count (u : (∀ i, I i) → F) :
    ((D.write z u).requests f).length ≤
      D.rows.length * (D.columns.length * D.cost + 2 * D.columns.length) := by
  apply Query.visit_count
  intro r _
  simp only [Query.requests_bind,Query.requests,List.append_nil]
  exact D.component_count f z u r

end Input
end GI.Vector.Coordinates.Decompose.Effective
