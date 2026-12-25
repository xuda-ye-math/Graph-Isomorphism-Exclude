module

public import GIMachine.Graph.Rooted.Formula.Tabulate
public import GITheory.Table.Label.Columns

@[expose] public section

/-!
# Repeating the active mask in both columns

The product numbering orders entire columns consecutively. This keeps
every bit of the first mask in the same relative position in the second.
-/

namespace GI.RAM.First.Direct

open Formula GI.Tables.Label

theorem copies {n : ℕ} (a : ℕ) (A : Finset (Fin n)) :
    (List.ofFn fun y => decide (y ∈ Columns.active a A)) =
      (List.replicate a (List.ofFn fun y => decide (y ∈ A))).flatten := by
  rw [List.ofFn_mul, ← List.ofFn_const]
  congr 2
  funext k
  congr 1
  funext x
  have eq : (⟨k.val * n + x.val, by
      have h := Nat.mul_le_mul_right n k.isLt
      rw [Nat.succ_mul] at h
      omega⟩ : Fin (a*n)) = Columns.tag k x := by
    apply Fin.ext
    change k.val * n + x.val = x.val + n * k.val
    ac_rfl
  rw [eq]
  simp only [Columns.mem_active, Columns.point_tag]

theorem duplicate {α : Type} {Γ : Context α} {n : α → ℕ} {A : ∀ i, Finset (Fin (n i))}
    (h : Word Γ (fun i => List.ofFn fun y => decide (y ∈ A i))) :
    Word Γ (fun i => List.ofFn fun y => decide (y ∈ Columns.active 2 (A i))) := by
  apply (h.append h).congr
  intro i
  rw [copies]
  simp [List.replicate_succ]

end GI.RAM.First.Direct
