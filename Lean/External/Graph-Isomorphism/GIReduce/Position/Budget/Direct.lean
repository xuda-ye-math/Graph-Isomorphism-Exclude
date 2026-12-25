module

public import GIReduce.Position.Budget.Actual
public import GIReduce.Table.Subset.Triple
public import GIReduce.Table.Subset.Restrict

@[expose] public section

/-!
# Direct solver for the mixed test rows

The solver runs on three subset coordinates and discards irrelevant
rows by padding. The actual complement acts trivially on the positions.
It can still contribute arbitrary constraints in every cell.
-/

namespace GI.Position.BudgetTest

open Tables.Subset

universe v
variable {S T : Type*} [Group S] [Group T] {A X : Type v} [Group A]
  [Fintype X] [DecidableEq X] (f : S →* Wreath A X) (d : Domain X)
  (t : ℕ) (s : List S) (b : List T) (hs : listGroup s = ⊤) (hb : listGroup b = ⊤)

abbrev valid : DecidablePred (Admissible (X := X) (Nat.card X) t) := fun r =>
  let : Decidable (Admissible (Fintype.card X) t r) := by unfold Admissible; infer_instance
  decidable_of_iff (Admissible (Fintype.card X) t r) (by rw [Nat.card_eq_fintype_card])

def movePoints : RightAction (S × T) X :=
  RightAction.ofPerm ((Wreath.projection A X).comp (f.comp (MonoidHom.fst _ _)))

include hs hb in
theorem product_top : listGroup (productGenerators s b) = ⊤ := by
  rw [listGroup_product,hs,hb]
  exact top_unique fun _ _ => ⟨Subgroup.mem_top _,Subgroup.mem_top _⟩

def direct : Solver ((eligible f t).comap (MonoidHom.fst S T)) :=
  let := valid (X := X) t
  let e := tripleSolver (movePoints f) d (productGenerators s b) (product_top s b hs hb)
  e.restrict _ _ _ (fun _ _ => rfl) (product_top s b hs hb)

theorem direct_bound : (direct f d t s b hs hb).bound ≤ 2^(24*Fintype.card X+9) :=
  triple_bound (movePoints f) d (productGenerators s b) (product_top s b hs hb)

end GI.Position.BudgetTest
