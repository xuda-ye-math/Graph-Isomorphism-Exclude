module

public import GITheory.Group.Linear.Orbit.Transitive
public import GITheory.Group.Blocks.Closure

@[expose] public section

/-!
# Finite span and greedy independent subsets

The ambient finite module is explicitly numbered. Close subsets of
its elements under scalar multiplication and addition in a bounded
number of passes. This gives a span test without searching through
all tuples of coefficients.
-/

namespace GI.Linear.Scan

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype K]
    [DecidableEq V] [Fintype V]

def expand (R : Finset V) : Finset V :=
  insert 0 (R ∪ ((R ×ˢ R).image (fun p => p.1 + p.2) ∪
    ((Finset.univ : Finset K) ×ˢ R).image (fun p => p.1 • p.2)))

omit [Fintype V] in
theorem grows (R : Finset V) : R ⊆ expand K R := by
  intro x hx
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)

def span (R : Finset V) : Finset V :=
  GI.Blocks.rounds (expand K) R (Fintype.card V)

theorem mem_span {x : V} {R : Finset V} :
    x ∈ span K R ↔ x ∈ Submodule.span K (R : Set V) := by
  constructor
  · suffices ∀ n, ∀ y ∈ GI.Blocks.rounds (expand K) R n,
        y ∈ Submodule.span K (R : Set V) from this _ _
    intro n
    induction n with
    | zero => exact fun _ hy => Submodule.subset_span hy
    | succ n ih =>
      intro y hy
      rw [GI.Blocks.rounds,expand,Finset.mem_insert,Finset.mem_union,Finset.mem_union] at hy
      rcases hy with rfl | h | h | h
      · exact Submodule.zero_mem _
      · exact ih y h
      · obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp h
        exact Submodule.add_mem _ (ih a (Finset.mem_product.mp hp).1)
          (ih b (Finset.mem_product.mp hp).2)
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp h
      exact Submodule.smul_mem _ a (ih b (Finset.mem_product.mp hp).2)
  intro hx
  have accept : ∀ y ∈ expand K (span K R), y ∈ span K R := by
    rw [show expand K (span K R) = span K R from
      GI.Blocks.rounds_fixed _ (grows K) R]
    exact fun _ h => h
  induction hx using Submodule.span_induction with
  | mem y hy => exact GI.Blocks.rounds_contains _ (grows K) R _ hy
  | zero => exact accept _ (Finset.mem_insert_self ..)
  | add a b _ _ ha hb =>
    exact accept _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩))))
  | smul a b _ hb =>
    exact accept _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(a,b),Finset.mem_product.mpr ⟨Finset.mem_univ a,hb⟩,rfl⟩))))

def greedy : List V → Finset V
  | [] => ∅
  | x :: l =>
    let R := greedy l
    if x ∈ span K R then R else insert x R

theorem greedy_subset (l : List V) : ∀ y ∈ greedy K l, y ∈ l := by
  induction l with
  | nil => simp [greedy]
  | cons x l ih =>
    intro y hy
    simp only [greedy] at hy
    split at hy
    · exact List.mem_cons_of_mem _ (ih _ hy)
    exact List.mem_cons.mpr ((Finset.mem_insert.mp hy).imp_right (ih _))

theorem greedy_indep (l : List V) : LinearIndepOn K id (greedy K l : Set V) := by
  induction l with
  | nil => simp [greedy]
  | cons x l ih =>
    simp only [greedy]
    split
    · exact ih
    rename_i hn
    rw [Finset.coe_insert]
    apply ih.insert
    rw [Set.image_id]
    exact mt (mem_span K).mpr hn

theorem greedy_spans (l : List V) :
    ∀ y ∈ l, y ∈ Submodule.span K (greedy K l : Set V) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro y hy
    simp only [greedy]
    split
    · rename_i h
      rcases List.mem_cons.mp hy with rfl|hh
      · exact (mem_span K).mp h
      exact ih y hh
    rw [Finset.coe_insert]
    rcases List.mem_cons.mp hy with rfl|hh
    · exact Submodule.subset_span (Set.mem_insert _ _)
    exact Submodule.span_mono (Set.subset_insert _ _) (ih y hh)

end GI.Linear.Scan
