module

public import GIReduce.LogSquared.Positions.FrameSearch
public import GITheory.Table.Subset.Choices

@[expose] public section

/-!
# Selecting the first prefix of half the frame threshold
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches

namespace FrameTree
variable {I : Type} [DecidableEq I] (u : I → ℕ)

def seed : List I → ℕ → Finset I
  | [], _ => ∅
  | i :: l, M => if M = 0 then ∅ else insert i (seed l (M - 2*u i))

theorem seed_subset (l : List I) (M : ℕ) : seed u l M ⊆ l.toFinset := by
  induction l generalizing M with
  | nil => simp [seed]
  | cons i l ih =>
    rw [seed,List.toFinset_cons]
    split
    · exact Finset.empty_subset _
    · exact Finset.insert_subset_insert i (ih _)

theorem seed_bounds (l : List I) (M e : ℕ) (hd : l.Nodup)
    (hu : ∀ i ∈ l, u i ≤ e) (ha : M ≤ 2 * ∑ i ∈ l.toFinset, u i) :
    M ≤ 2 * ∑ i ∈ seed u l M, u i ∧ 2 * ∑ i ∈ seed u l M, u i ≤ M + 2*e := by
  induction l generalizing M with
  | nil => simpa [seed] using ha
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    have hn : i ∉ l.toFinset := by simpa using hi
    rw [List.toFinset_cons,Finset.sum_insert hn] at ha
    rw [seed]
    split
    · simp_all
    · have hu' := hu i List.mem_cons_self
      have hh := ih (M-2*u i) hl (fun j hj => hu j (List.mem_cons_of_mem _ hj)) (by omega)
      rw [Finset.sum_insert (fun h => hn (seed_subset u l _ h))]
      by_cases hm : M ≤ 2*u i
      · rw [Nat.sub_eq_zero_of_le hm]
        have hz : seed u l 0 = ∅ := by cases l <;> simp [seed]
        rw [hz,Finset.sum_empty]
        omega
      · omega

def pivot (J : Finset I) (M : ℕ) := seed u J.toList M

theorem pivot_bounds (J : Finset I) (M : ℕ)
    (hu : ∀ i ∈ J, 2*u i ≤ M) (ha : M < ∑ i ∈ J, u i) :
    pivot u J M ⊆ J ∧ M ≤ 2 * ∑ i ∈ pivot u J M, u i ∧
      ∑ i ∈ pivot u J M, u i ≤ M := by
  have he := seed_bounds u J.toList M (M/2) J.nodup_toList
    (fun i hi => by have := hu i (Finset.mem_toList.mp hi); omega)
    (by rw [Finset.toList_toFinset]; omega)
  unfold pivot
  exact ⟨by simpa using seed_subset u J.toList M, he.1, by omega⟩

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

