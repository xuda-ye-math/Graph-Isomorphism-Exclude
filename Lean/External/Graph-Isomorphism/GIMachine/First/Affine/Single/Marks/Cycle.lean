module

public import GITheory.Table.Label.Marks

@[expose] public section

/-!
# A three-cycle in one factor of a natural column

For three distinct letters the test permutation swaps two pairs
inside the specified factor. On a repeated letter we use the identity
and reject the triple separately. This gives a total query on the
direct product, including all inputs to the two majority counts.
-/

namespace GI.RAM.First.Affine.Single.Marks

open GI.Tables.Label GI.Tables.Label.Columns GI.Tables.Label.Decode

variable {r v : ℕ}

def distinct (x y z : Fin v) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z

instance (x y z : Fin v) : Decidable (distinct x y z) := by
  unfold distinct
  infer_instance

def cycle (x y z : Fin v) : Alt v :=
  if h : distinct x y z then
    ⟨_,(Equiv.Perm.isThreeCycle_swap_mul_swap_same h.1 h.2.1 h.2.2).mem_alternatingGroup⟩
  else 1

def query (k : Fin r) (x y z : Fin v) : Equiv.Perm (Fin (r*v)) :=
  if distinct x y z then
    Equiv.swap (tag k x) (tag k y) * Equiv.swap (tag k x) (tag k z)
  else 1

theorem triple_iff (U : Subgroup (Fin r → Alt v)) (k : Fin r) (x y z : Fin v) :
    Simple.Support.triple (GI.Tables.Label.Marks.piece U k) x y z ↔
      distinct x y z ∧ Factors.single k (cycle x y z) ∈ U := by
  by_cases h : distinct x y z
  · have eq : (cycle x y z).val = Equiv.swap x y * Equiv.swap x z := by
      rw [cycle, dite_eq_left h]
    rw [and_iff_right h, Simple.Support.triple, and_iff_right h.1, and_iff_right h.2.1,
      and_iff_right h.2.2, ← eq]
    exact Subgroup.mem_map_iff_mem (Alt v).subtype_injective
  · exact iff_of_false (fun ht => h ⟨ht.1,ht.2.1,ht.2.2.1⟩) (fun ht => h ht.1)

theorem swap_tag (k : Fin r) (x y t : Fin v) :
    Equiv.swap (tag k x) (tag k y) (tag k t) = tag k (Equiv.swap x y t) := by
  simp only [Equiv.swap_apply_def, (tag_injective k).eq_iff]
  split_ifs <;> rfl

theorem query_tag (k : Fin r) (x y z : Fin v) (i : Fin r) (t : Fin v) :
    query k x y z (tag i t) = tag i ((Factors.single k (cycle x y z) i).val t) := by
  by_cases e : i = k
  · subst i
    rw [Factors.single_apply, query, cycle]
    split
    · rw [Equiv.Perm.mul_apply, swap_tag, swap_tag]
      rfl
    · rfl
  have diff (b : Fin v) : tag i t ≠ tag k b :=
    fun he => e (by simpa only [column_tag] using congrArg column he)
  have trivial : Factors.single k (cycle x y z) i = 1 := Pi.mulSingle_eq_of_ne e _
  rw [trivial, query]
  split
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (diff x) (diff z),
      Equiv.swap_apply_of_ne_of_ne (diff x) (diff y)]
    rfl
  · rfl

end GI.RAM.First.Affine.Single.Marks
