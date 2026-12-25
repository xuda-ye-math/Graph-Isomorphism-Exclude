module

public import GIE.Labels.Reply
public import GITheory.Group.Services.Search.Small
public import GITheory.Table.ColorSwaps

@[expose] public section

/-! # The factorial boundary solver enumerates point maps only -/

noncomputable section

namespace GIE.Labels

open GI

theorem swap_count (b : ℕ) :
    Nat.card (listGroup (Tables.swaps b)) = b.factorial := by
  rw [Tables.swaps_generate, Subgroup.card_top, Nat.card_perm, Nat.card_fin]

def candidates (b : ℕ) := Service.elements (Tables.swaps b) b.factorial

theorem count_candidates (b : ℕ) : (candidates b).length ≤ b.factorial :=
  (Service.elements_bound _ _).trans (swap_count _).le

theorem candidate {b : ℕ} (f : Map b) : f ∈ candidates b :=
  (Service.elements_iff _ (swap_count b).le f).mpr (by rw [Tables.swaps_generate]; trivial)

variable {b : ℕ} (X Y : List (Row b))

def hits : List (Map b) := by
  classical
  exact (candidates b).filter fun f => decide (Matches X Y f)

theorem hits_iff (f : Map b) : f ∈ hits X Y ↔ Matches X Y f := by
  simp only [hits, List.mem_filter, candidate, true_and, decide_eq_true_eq]

theorem hits_bound : (hits X Y).length ≤ b.factorial :=
  (List.length_filter_le ..).trans (count_candidates b)

def solve : FullReply b :=
  ((hits X Y).head?, compressGenerators (hits X X), compressGenerators (hits Y Y))

theorem solve_correct : Correct X Y (solve X Y) := by
  refine ⟨?_, ?_, compress_self _ (hits_iff X X), compress_self _ (hits_iff Y Y)⟩
  · intro f hf
    exact (hits_iff X Y f).mp (List.mem_of_mem_head? hf)
  · change (hits X Y).head? = none ↔ _
    rw [List.head?_eq_none_iff, List.eq_nil_iff_forall_not_mem, not_exists]
    simp only [hits_iff]

theorem solve_empty : listGroup (solve ([] : List (Row b)) []).2.1 = ⊤ := by
  rw [(solve_correct _ _).2.2.1.2]
  exact top_unique fun f _ => empty_matches f

theorem solve_small (h : b ≤ 1) :
    (solve X Y).1 = some 1 ↔ Matches X Y 1 := by
  have : Subsingleton (Fin b) := ⟨fun i j => Fin.ext (by omega)⟩
  constructor
  · exact (solve_correct X Y).1 1
  · intro h₁
    cases he : (solve X Y).1 with
    | none => exact False.elim ((solve_correct X Y).2.1.mp he ⟨1,h₁⟩)
    | some f => exact congrArg some (Subsingleton.elim _ _)

end GIE.Labels
