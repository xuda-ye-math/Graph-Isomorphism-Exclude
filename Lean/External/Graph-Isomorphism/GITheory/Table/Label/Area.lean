module

public import GITheory.Table.Label.Split

@[expose] public section

/-!
# Counting by rectangular table area

The sum of the areas for all fiber pairs is at most the original area.
When splitting into I fragments, sum over the disjoint target fibers
and use the full expanded source list as an upper bound. This costs at
most I² times the original area without any uniformity assumption on
the retained fiber sizes.
-/

namespace GI.Tables.Label

variable {H I J : Type*} [Group H]

private theorem filter_count (l : List I) (p : I → Bool) :
    (l.filter p).length + (l.filter fun i => !p i).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases he : p a <;> simp only [List.filter_cons, he, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem filters_bound (l r : List I) (p : I → I → Bool)
    (h : r.Pairwise (fun i j => ∀ x, p i x → ¬ p j x)) :
    (r.map fun i => (l.filter (p i)).length).sum ≤ l.length := by
  induction r generalizing l with
  | nil => exact Nat.zero_le _
  | cons i r ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp h
    have he := ih (l.filter fun x => !p i x) ht
    have hf (j : I) (hj : j ∈ r) :
        ((l.filter fun x => !p i x).filter (p j)).length = (l.filter (p j)).length := by
      rw [List.filter_filter]
      apply congrArg List.length
      apply List.filter_congr
      intro x _
      cases h₁ : p i x
      · simp
      · simp [Bool.eq_false_iff.mpr (hd j hj x h₁)]
    rw [List.map_congr_left hf] at he
    rw [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left he _).trans (filter_count l (p i)).le

namespace Side

variable (L : Side H I) (R : Side H J) (N : Subgroup H) [DecidablePred (· ∈ N)]

def area := L.rows.length * R.rows.length

theorem group_count : (L.groups N).rows.length ≤ L.rows.length := (L.groups_sub N).length_le

theorem fiber_count (i : I) : (L.fiber N i).rows.length ≤ L.rows.length :=
  List.length_filter_le _ _

theorem total_fibers :
    ((L.groups N).rows.map fun i => (L.fiber N i).rows.length).sum ≤ L.rows.length := by
  have h := L.groups_distinct N
  apply filters_bound L.rows (L.groups N).rows (L.test N)
  apply h.1.pairwise_of_forall_ne
  intro i hi j hj hn x hx hy
  exact hn (h.2 hi hj (((L.test_iff N i x).mp hx).trans ((L.test_iff N j x).mp hy).symm))

theorem grouped_area : (L.groups N).area (R.groups N) ≤ L.area R :=
  Nat.mul_le_mul (L.group_count N) (R.group_count N)

omit [Group H] in
theorem sum_scale {A : Type*} (l : List A) (c : ℕ) (f : A → ℕ) :
    (l.map fun i => c * f i).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

omit [Group H] in
theorem sum_product {A B : Type*} (l : List A) (r : List B) (f : A → ℕ) (g : B → ℕ) :
    ((l ×ˢ r).map fun p => f p.1 * g p.2).sum = (l.map f).sum * (r.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he := sum_scale r (f a) g
    simp only [List.product_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, he, ih, List.map_cons, List.sum_cons, Nat.add_mul]

theorem fibers_area :
    (((L.groups N).rows ×ˢ (R.groups N).rows).map fun p =>
      (L.fiber N p.1).area (R.fiber N p.2)).sum ≤ L.area R := by
  unfold area
  rw [sum_product _ _ (fun i => (L.fiber N i).rows.length) (fun j => (R.fiber N j).rows.length)]
  exact Nat.mul_le_mul (L.total_fibers N) (R.total_fibers N)

theorem fragment_area (l : List H) (u : I × H) :
    ((targets R N l).map fun v =>
      ((L.fragments l).fiber N u).area ((R.fragments l).fiber N v)).sum ≤
        l.length ^ 2 * L.area R := by
  unfold area
  rw [sum_scale _ _ (fun v => ((R.fragments l).fiber N v).rows.length)]
  apply le_trans (Nat.mul_le_mul ((L.fragments l).fiber_count N u) ((R.fragments l).total_fibers N))
  rw [L.fragments_length, R.fragments_length, Nat.pow_two, Nat.mul_mul_mul_comm,
    Nat.mul_comm (L.rows.length * R.rows.length)]

end Side

end GI.Tables.Label
