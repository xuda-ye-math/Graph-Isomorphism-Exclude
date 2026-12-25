module

public import GIReduce.Auxiliary.SingleExponential.Recursion.Input
public import GITheory.Auxiliary.SingleExponential.Forest.Count

@[expose] public section

/-!
# A fixed order on each set of immediate children

The original letter list determines the increasing order of the masks.
Filtering this list once for the tree and again for a vertex gives a
numbering independent of the construction history of that tree.
-/

namespace GI.Auxiliary.SingleExponential.Recursion.TreeOrder

variable (q : Instance) (T : Forest.Tree q.X)

def nodes :=
  (Tables.Subset.choices q.D.letters.points q.D.letters.points.length).filter
    fun u => decide (u ∈ T.nodes)

theorem nodup : (nodes q T).Nodup :=
  (Tables.Subset.choices_nodup q.D.letters.distinct _).filter _

@[simp] theorem member (u : Finset q.X) : u ∈ nodes q T ↔ u ∈ T.nodes := by
  have hall : u ∈ Tables.Subset.choices q.D.letters.points q.D.letters.points.length := by
    apply (Tables.Subset.mem_choices _ q.D.letters.full).mpr
    rw [← List.toFinset_card_of_nodup q.D.letters.distinct]
    exact Finset.card_le_card fun x _ => List.mem_toFinset.mpr (q.D.letters.full x)
  simp only [nodes,List.mem_filter,hall,true_and,decide_eq_true_eq]

theorem recover : (nodes q T).toFinset = T.nodes :=
  Finset.ext fun u => List.mem_toFinset.trans (member q T u)

theorem count : (nodes q T).length = T.nodes.card := by
  rw [← List.toFinset_card_of_nodup (nodup q T),recover]

variable (u : Finset q.X)

def children := (nodes q T).filter fun w => decide (w ∈ T.children u)

theorem distinct : (children q T u).Nodup := (nodup q T).filter _

@[simp] theorem child (w : Finset q.X) : w ∈ children q T u ↔ w ∈ T.children u := by
  rw [children,List.mem_filter,member,decide_eq_true_eq]
  exact and_iff_right_of_imp fun h => (T.child.mp h).1

theorem arity : (children q T u).length = (T.children u).card := by
  rw [← List.toFinset_card_of_nodup (distinct q T u)]
  exact congrArg Finset.card (Finset.ext fun w => List.mem_toFinset.trans (child q T u w))

def labels : T.children u ≃ Fin (children q T u).length where
  toFun w := ⟨_,List.idxOf_lt_length_of_mem ((child q T u w.val).mpr w.property)⟩
  invFun i := ⟨(children q T u).get i,(child q T u _).mp (List.get_mem _ _)⟩
  left_inv w := Subtype.ext
    (List.idxOf_get (List.idxOf_lt_length_of_mem ((child q T u w.val).mpr w.property)))
  right_inv i := Fin.ext (List.get_idxOf (distinct q T u) i)

@[simp] theorem label_val (w : T.children u) :
    (labels q T u w).val = (children q T u).idxOf w.val := rfl

@[simp] theorem label_at (i : Fin (children q T u).length) :
    ((labels q T u).symm i).val = (children q T u).get i := rfl

end GI.Auxiliary.SingleExponential.Recursion.TreeOrder
