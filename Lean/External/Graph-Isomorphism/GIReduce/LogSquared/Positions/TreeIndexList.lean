module

public import GIReduce.LogSquared.Positions.TreeMarked

@[expose] public section

/-!
# Enumerate admissible rows by filtering the existing frame roster
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches


namespace Batch
variable {G I : Type} [Group G] [DecidableEq I] [Fintype I] {A : Named G I}
    (D : A.Catalogue) (B : Finset I) (t k : ℕ)

def selected := (D.rows t k).filter (fun x => decide (FrameTree.tags (A := A) x ⊆ B))

theorem selected_iff (x : A.Frame) : x ∈ selected D B t k ↔
    A.allowed t k x ∧ FrameTree.tags (A := A) x ⊆ B := by
  rw [selected,List.mem_filter,D.rows_iff,decide_eq_true_eq]

def indexList : List (Index A B t k) :=
  (selected D B t k).attachWith _ (fun x hx => (selected_iff D B t k x).mp hx)

theorem index_mem (i : Index A B t k) : i ∈ indexList D B t k :=
  (List.mem_attachWith _ i).mpr ((selected_iff D B t k _).mpr i.property)

theorem index_length : (indexList D B t k).length ≤ (D.rows t k).length := by
  exact List.length_attachWith.trans_le (List.length_filter_le _ _)

variable [DecidableEq (Index A B t k)]

abbrev enumeration := Fintype.ofList _ (index_mem D B t k)

theorem index_count :
    let _ := enumeration D B t k
    Fintype.card (Index A B t k) ≤ (D.rows t k).length := by
  intro inst
  have he : (indexList D B t k).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (index_mem D B t k i))
  rw [← Finset.card_univ,← he]
  exact (List.toFinset_card_le _).trans (index_length D B t k)

end Batch

end Mixed
end GI.LogSquared.Positions
end

