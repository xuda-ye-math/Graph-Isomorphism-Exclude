module

public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-! # Record only the state actually returned by the previous stage -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula

variable {α : Type} {Γ : Formula.Context α}

namespace BoundedPass
variable {N B : α → ℕ} {S : α → ℕ → Type}
    (put : ∀ i j, S i j → Bits) (start : ∀ i, S i 0)
    (step : ∀ i (j : Fin (N i)), S i j.val → S i (j.val+1))

def path (i : α) : (j : ℕ) → j ≤ N i → S i j
  | 0, _ => start i
  | j+1, h => step i ⟨j,h⟩ (path i j (Nat.le_of_succ_le h))

def tape (i : α) (j : ℕ) :=
  if h : j ≤ N i then put i j (path start step i j h) else []

theorem read (i : α) (j : ℕ) (h : j ≤ N i) :
    tape put start step i j = put i j (path start step i j h) :=
  dite_eq_left h

theorem advance (i : α) (j : Fin (N i)) :
    tape put start step i (j.val+1) = put i (j.val+1)
      (step i j (path start step i j.val j.isLt.le)) := by
  rw [read _ _ _ _ _ j.isLt,path]

end BoundedPass

end GI.LogSquared.FrameRAM
end
